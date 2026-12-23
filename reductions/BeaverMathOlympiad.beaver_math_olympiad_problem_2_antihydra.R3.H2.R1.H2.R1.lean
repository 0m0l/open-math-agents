import OMAReductions.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R3_H2_R1

/-
# Antihydra (BMO#2): Breaking the `22 / 15` Barrier via Beta-Integral Trinomial Bounds, Prime-Power Binomial Kummer Divisors, and a 6-Weight Karp Lyapunov Potential (`R3.H2.R1.H2.R1`)

This reduction advances the analytic and computational frontier on the open Syracuse leaf
`R3.H2.R1.H2` (`100000 < k`), splitting it into the finite Syracuse range `H1` (`100000 < k ≤ 200000`,
corresponding to `N = 400719`) and the asymptotic tail `H2` (`200000 < k`).

In addition to `H1`, `H2`, and `main`, this file proves four self-contained public theorems with
zero custom definitions in their signatures:
1. `pade_beta_integral_trinomial_bound`: exact pure-`ℚ` Beta-integral representation and
   Bernstein-positive trinomial upper bound for the alternating Pade numerator `P_{s,p,q}(-8)`,
   capturing full alternating sign cancellation for all `q < s` and all `p ≥ 0` (including
   super-diagonal `p ≥ s`).
2. `pade_kummer_prime_power_divisor`: upgrades `R3.H2.R1`'s `l ∣ coeff` theorem to full
   prime-power multiplicity `l ^ c ∣ coeff` across all `m < s + p` triggering Kummer carry.
3. `pade_universal_binomial_kummer_divisor`: proves without Prime Number Theorem, Chebyshev
   bounds, or Stirling's formula that for every `{U, U, 2t}` balanced scaling
   `(s, p, q) = ((U + 2*t)*r, U*r, 2*t*r)`, an odd common coefficient divisor `D` satisfies
   `((U + t)^(U + t) * t^t)^r ≤ ((U + t)*r + 1) * ((2*U + 2*t)*r) * D * (U^U * (2*t)^(2*t))^r`.
4. `antihydra_beats_twenty_two_fifteenths_barrier`: combining (1)-(3), super-diagonal Pade
   approximants (`p ≥ s`), and a 6-weight piecewise-linear Karp Lyapunov potential over 11
   certified intervals on `[7/20, 17/29]`, proves `15 ^ E(n) * (n + 1) ≤ 4000000000 * 22 ^ E(n)`
   for every `n`, yielding `E(n) ≥ log_{22/15}(n) - O(1) ≈ 2.61142 * ln(n)` (+20.26% past
   `log_2(3)` and +5.88% past `R3.H2.R1`'s `3 / 2` barrier).
-/

namespace OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R3_H2_R1_H2_R1

/- ### Section 1: Finite sums, binomial coefficients, and binomial-theorem bounds -/

private def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

private theorem sumRange_succ (n : Nat) (f : Nat → Int) :
    sumRange (n + 1) f = sumRange n f + f n := rfl

private theorem sumRange_succ_shift (n : Nat) (f : Nat → Int) :
    sumRange (n + 1) f = f 0 + sumRange n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [sumRange_succ, ih, sumRange_succ]
    omega

private theorem sumRange_add (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange_succ, ih]
    omega

private theorem sumRange_sub (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i - g i) = sumRange n f - sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange_succ, ih]
    omega

private theorem sumRange_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange_succ, ih, Int.mul_add]

private theorem sumRange_mul_right (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun i => f i * c) = sumRange n f * c := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange_succ, ih, Int.add_mul]

private theorem sumRange_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumRange_succ, sumRange_succ, ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem sumRange_zero (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumRange, ih]

private theorem sumRange_natAbs_le (n : Nat) (f : Nat → Int) (B : Nat)
    (h : ∀ i, i < n → (f i).natAbs ≤ B) :
    (sumRange n f).natAbs ≤ n * B := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [sumRange_succ]
    have h1 := Int.natAbs_add_le (sumRange n f) (f n)
    have h2 := ih (fun i hi => h i (by omega))
    have h3 := h n (by omega)
    have hmul : (n + 1) * B = n * B + B := Nat.succ_mul n B
    omega

private theorem sumRange_nonneg (n : Nat) (f : Nat → Int) (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumRange n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    rw [sumRange_succ]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    omega

private theorem sumRange_term_le (n : Nat) (f : Nat → Int) (h : ∀ i, i < n → 0 ≤ f i)
    (k : Nat) (hk : k < n) : f k ≤ sumRange n f := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [sumRange_succ]
    by_cases hkm : k = m
    · subst hkm
      have h1 := sumRange_nonneg k f (fun i hi => h i (by omega))
      omega
    · have h1 := ih (fun i hi => h i (by omega)) (by omega)
      have h2 := h m (by omega)
      omega

private def padeBinom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => padeBinom n k + padeBinom n (k + 1)

private theorem padeBinom_zero (n : Nat) : padeBinom n 0 = 1 := by
  cases n <;> rfl

private theorem padeBinom_eq_zero_of_lt : ∀ {n k : Nat}, n < k → padeBinom n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    simp only [padeBinom]
    rw [padeBinom_eq_zero_of_lt (by omega), padeBinom_eq_zero_of_lt (by omega)]

private theorem padeBinom_self : ∀ n : Nat, padeBinom n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [padeBinom]
    rw [padeBinom_self n, padeBinom_eq_zero_of_lt (by omega)]

private theorem padeBinom_pos : ∀ {n k : Nat}, k ≤ n → 0 < padeBinom n k
  | n, 0, _ => by rw [padeBinom_zero]; omega
  | 0, k + 1, h => by omega
  | n + 1, k + 1, h => by
    simp only [padeBinom]
    have h1 : 0 < padeBinom n k := padeBinom_pos (by omega)
    omega

private theorem padeBinom_symm : ∀ (n k : Nat), k ≤ n → padeBinom n (n - k) = padeBinom n k
  | 0, 0, _ => rfl
  | n + 1, 0, _ => by simp [padeBinom_zero, padeBinom_self]
  | n + 1, k + 1, h => by
    by_cases hkn : k = n
    · subst hkn; simp [padeBinom_zero, padeBinom_self]
    · have hsub : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
      rw [hsub]
      simp only [padeBinom]
      have h1 : padeBinom n (n - (k + 1)) = padeBinom n (k + 1) := padeBinom_symm n (k + 1) (by omega)
      have h2 : n - (k + 1) + 1 = n - k := by omega
      rw [h2, padeBinom_symm n k (by omega), h1, Nat.add_comm]

private theorem sumInt_binom (n a b : Nat) :
    (((a + b) ^ n : Nat) : Int) =
      sumRange (n + 1) (fun k => ((padeBinom n k * a ^ k * b ^ (n - k) : Nat) : Int)) := by
  induction n with
  | zero => simp [sumRange, padeBinom_zero]
  | succ n ih =>
    have hpow : (((a + b) ^ (n + 1) : Nat) : Int) =
        (((a + b) ^ n : Nat) : Int) * ((a : Int) + (b : Int)) := by
      rw [Nat.pow_succ]; grind
    rw [hpow, ih, Int.mul_add, ← sumRange_mul_right, ← sumRange_mul_right]
    have hRHS : sumRange (n + 1 + 1) (fun k => ((padeBinom (n + 1) k * a ^ k * b ^ (n + 1 - k) : Nat) : Int)) =
        (((padeBinom (n + 1) 0 * a ^ 0 * b ^ (n + 1 - 0) : Nat) : Int) +
          sumRange n (fun i => ((padeBinom (n + 1) (i + 1) * a ^ (i + 1) * b ^ (n + 1 - (i + 1)) : Nat) : Int))) +
        ((padeBinom (n + 1) (n + 1) * a ^ (n + 1) * b ^ (n + 1 - (n + 1)) : Nat) : Int) := by
      rw [sumRange_succ (n + 1), sumRange_succ_shift n]
    have hsplit : sumRange n (fun i => ((padeBinom (n + 1) (i + 1) * a ^ (i + 1) * b ^ (n + 1 - (i + 1)) : Nat) : Int)) =
        sumRange n (fun i => ((padeBinom n i * a ^ (i + 1) * b ^ (n - i) : Nat) : Int)) +
        sumRange n (fun i => ((padeBinom n (i + 1) * a ^ (i + 1) * b ^ (n - i) : Nat) : Int)) := by
      rw [← sumRange_add]
      apply sumRange_congr; intro i hi
      have hsub : n + 1 - (i + 1) = n - i := by omega
      rw [hsub]
      simp only [padeBinom]
      grind
    have hA : sumRange (n + 1) (fun k => ((padeBinom n k * a ^ k * b ^ (n - k) : Nat) : Int) * (a : Int)) =
        sumRange n (fun i => ((padeBinom n i * a ^ (i + 1) * b ^ (n - i) : Nat) : Int)) +
        ((padeBinom (n + 1) (n + 1) * a ^ (n + 1) * b ^ (n + 1 - (n + 1)) : Nat) : Int) := by
      rw [sumRange_succ]
      congr 1
      · apply sumRange_congr; intro i hi
        rw [Nat.pow_succ]; grind
      · rw [padeBinom_self, padeBinom_self, Nat.sub_self, Nat.sub_self, Nat.pow_zero, Nat.pow_succ]
        grind
    have hB : sumRange (n + 1) (fun k => ((padeBinom n k * a ^ k * b ^ (n - k) : Nat) : Int) * (b : Int)) =
        ((padeBinom (n + 1) 0 * a ^ 0 * b ^ (n + 1 - 0) : Nat) : Int) +
        sumRange n (fun i => ((padeBinom n (i + 1) * a ^ (i + 1) * b ^ (n - i) : Nat) : Int)) := by
      rw [sumRange_succ_shift]
      congr 1
      · rw [padeBinom_zero, padeBinom_zero, Nat.sub_zero, Nat.sub_zero, Nat.pow_zero, Nat.pow_succ]
        grind
      · apply sumRange_congr; intro i hi
        have hsub : n - i = (n - (i + 1)) + 1 := by omega
        rw [hsub, Nat.pow_succ]; grind
    rw [hRHS, hsplit, hA, hB]; omega

private theorem padeBinom_term_le (n k a b : Nat) (hk : k ≤ n) :
    padeBinom n k * a ^ k * b ^ (n - k) ≤ (a + b) ^ n := by
  have hsum := sumInt_binom n a b
  have hle := sumRange_term_le (n + 1)
    (fun i => ((padeBinom n i * a ^ i * b ^ (n - i) : Nat) : Int))
    (fun _ _ => Int.natCast_nonneg _) k (by omega)
  omega

/-- Binomial theorem for `(1 - z)^s` over `Int`. -/
private theorem one_sub_pow (s : Nat) (z : Int) :
    (1 - z) ^ s = sumRange (s + 1) (fun k => (-1 : Int) ^ k * (padeBinom s k : Int) * z ^ k) := by
  induction s with
  | zero => simp [sumRange, padeBinom_zero]
  | succ s ih =>
    rw [Int.pow_succ, ih, Int.mul_sub, Int.mul_one, ← sumRange_mul_right]
    have hRHS : sumRange (s + 1 + 1) (fun k => (-1 : Int) ^ k * (padeBinom (s + 1) k : Int) * z ^ k) =
        ((-1 : Int) ^ 0 * (padeBinom (s + 1) 0 : Int) * z ^ 0 +
          sumRange s (fun i => (-1 : Int) ^ (i + 1) * (padeBinom (s + 1) (i + 1) : Int) * z ^ (i + 1))) +
        (-1 : Int) ^ (s + 1) * (padeBinom (s + 1) (s + 1) : Int) * z ^ (s + 1) := by
      rw [sumRange_succ (s + 1), sumRange_succ_shift s]
    have hsplit : sumRange s (fun i => (-1 : Int) ^ (i + 1) * (padeBinom (s + 1) (i + 1) : Int) * z ^ (i + 1)) =
        sumRange s (fun i => (-1 : Int) ^ (i + 1) * (padeBinom s i : Int) * z ^ (i + 1)) +
        sumRange s (fun i => (-1 : Int) ^ (i + 1) * (padeBinom s (i + 1) : Int) * z ^ (i + 1)) := by
      rw [← sumRange_add]
      apply sumRange_congr; intro i _
      simp only [padeBinom]; grind
    have h1 : sumRange (s + 1) (fun k => (-1 : Int) ^ k * (padeBinom s k : Int) * z ^ k) =
        ((-1 : Int) ^ 0 * (padeBinom (s + 1) 0 : Int) * z ^ 0) +
        sumRange s (fun i => (-1 : Int) ^ (i + 1) * (padeBinom s (i + 1) : Int) * z ^ (i + 1)) := by
      rw [sumRange_succ_shift]; simp [padeBinom_zero]
    have h2 : sumRange (s + 1) (fun k => (-1 : Int) ^ k * (padeBinom s k : Int) * z ^ k * z) =
        -(sumRange s (fun i => (-1 : Int) ^ (i + 1) * (padeBinom s i : Int) * z ^ (i + 1)) +
          (-1 : Int) ^ (s + 1) * (padeBinom (s + 1) (s + 1) : Int) * z ^ (s + 1)) := by
      rw [sumRange_succ]
      have hmid : sumRange s (fun k => (-1 : Int) ^ k * (padeBinom s k : Int) * z ^ k * z) =
          -sumRange s (fun i => (-1 : Int) ^ (i + 1) * (padeBinom s i : Int) * z ^ (i + 1)) := by
        rw [show -sumRange s (fun i => (-1 : Int) ^ (i + 1) * (padeBinom s i : Int) * z ^ (i + 1)) =
            (-1 : Int) * sumRange s (fun i => (-1 : Int) ^ (i + 1) * (padeBinom s i : Int) * z ^ (i + 1)) by omega]
        rw [← sumRange_mul_left]
        apply sumRange_congr; intro i _
        rw [Int.pow_succ (-1), Int.pow_succ z]; grind
      have hlast : (-1 : Int) ^ s * (padeBinom s s : Int) * z ^ s * z =
          -((-1 : Int) ^ (s + 1) * (padeBinom (s + 1) (s + 1) : Int) * z ^ (s + 1)) := by
        rw [padeBinom_self, padeBinom_self, Int.pow_succ (-1), Int.pow_succ z]; grind
      rw [hmid, hlast]; omega
    rw [h1, h2, hRHS, hsplit]; omega

/- ### Section 2: Exact Padé polynomials `P`, `Q`, `T` and closed-form Wronskian -/

private def padeP (s p q : Nat) (z : Int) : Int :=
  sumRange (p + 1) (fun j => ((padeBinom (s - q - 1 + j) j * padeBinom (p + q - j) q : Nat) : Int) * z ^ j)

private def padeQ (s p q : Nat) (z : Int) : Int :=
  sumRange (q + 1) (fun k => (-1 : Int) ^ k * ((padeBinom (s + p) k * padeBinom (p + q - k) p : Nat) : Int) * z ^ k)

private def padeT (s p q : Nat) (z : Int) : Int :=
  (-1 : Int) ^ (q + 1) *
    sumRange (s - q) (fun i => ((padeBinom (p + i) p * padeBinom (s - 1 - i) q : Nat) : Int) * (1 - z) ^ i)

/-- Base case `q = 0` of the exact Padé identity. -/
private theorem pade_identity_q0 (s p : Nat) (hs : 0 < s) (z : Int) :
    padeP s p 0 z * (1 - z) ^ s - padeQ s p 0 z = z ^ (p + 1) * padeT s p 0 z := by
  have hQ : ∀ m, padeQ m p 0 z = 1 := by
    intro m; simp [padeQ, sumRange, padeBinom_zero, padeBinom_self]
  rw [hQ s]
  induction s with
  | zero => omega
  | succ s ih =>
    cases s with
    | zero =>
      have hP1 : padeP 1 p 0 z * (1 - z) = 1 - z ^ (p + 1) := by
        unfold padeP
        have hsimpl : sumRange (p + 1) (fun j => ((padeBinom (1 - 0 - 1 + j) j * padeBinom (p + 0 - j) 0 : Nat) : Int) * z ^ j) =
            sumRange (p + 1) (fun j => z ^ j) := by
          apply sumRange_congr; intro j _
          have : 1 - 0 - 1 + j = j := by omega
          rw [this, padeBinom_self, padeBinom_zero]; simp
        rw [hsimpl, Int.mul_sub, Int.mul_one, ← sumRange_mul_right]
        have hgeom : ∀ n : Nat,
            sumRange (n + 1) (fun j => z ^ j) - sumRange (n + 1) (fun i => z ^ i * z) = 1 - z ^ (n + 1) := by
          intro n
          induction n with
          | zero => simp [sumRange]
          | succ m ihm =>
            rw [sumRange_succ (m + 1), sumRange_succ (m + 1)]
            have hlast : z ^ (m + 1) * z = z ^ (m + 1 + 1) := (Int.pow_succ z (m + 1)).symm
            rw [hlast]; omega
        exact hgeom p
      have hT1 : padeT 1 p 0 z = -1 := by
        simp [padeT, sumRange, padeBinom_self]
      rw [Int.pow_one, hP1, hT1]
      grind
    | succ s =>
      have hstepP : padeP (s + 2) p 0 z * (1 - z) =
          padeP (s + 1) p 0 z - (padeBinom (s + 1 + p) p : Int) * z ^ (p + 1) := by
        unfold padeP
        rw [Int.mul_sub, Int.mul_one, ← sumRange_mul_right]
        rw [sumRange_succ_shift p (fun j => ((padeBinom (s + 2 - 0 - 1 + j) j * padeBinom (p + 0 - j) 0 : Nat) : Int) * z ^ j)]
        rw [sumRange_succ p (fun j => ((padeBinom (s + 2 - 0 - 1 + j) j * padeBinom (p + 0 - j) 0 : Nat) : Int) * z ^ j * z)]
        rw [sumRange_succ_shift p (fun j => ((padeBinom (s + 1 - 0 - 1 + j) j * padeBinom (p + 0 - j) 0 : Nat) : Int) * z ^ j)]
        have h0 : ((padeBinom (s + 2 - 0 - 1 + 0) 0 * padeBinom (p + 0 - 0) 0 : Nat) : Int) * z ^ 0 =
            ((padeBinom (s + 1 - 0 - 1 + 0) 0 * padeBinom (p + 0 - 0) 0 : Nat) : Int) * z ^ 0 := by
          simp [padeBinom_zero]
        have hmid : sumRange p (fun i => ((padeBinom (s + 2 - 0 - 1 + (i + 1)) (i + 1) * padeBinom (p + 0 - (i + 1)) 0 : Nat) : Int) * z ^ (i + 1)) -
            sumRange p (fun i => ((padeBinom (s + 2 - 0 - 1 + i) i * padeBinom (p + 0 - i) 0 : Nat) : Int) * z ^ i * z) =
            sumRange p (fun i => ((padeBinom (s + 1 - 0 - 1 + (i + 1)) (i + 1) * padeBinom (p + 0 - (i + 1)) 0 : Nat) : Int) * z ^ (i + 1)) := by
          rw [← sumRange_sub]
          apply sumRange_congr; intro i _
          have ha : s + 2 - 0 - 1 + (i + 1) = (s + 1 + i) + 1 := by omega
          have hb : s + 2 - 0 - 1 + i = s + 1 + i := by omega
          have hc : s + 1 - 0 - 1 + (i + 1) = s + 1 + i := by omega
          rw [ha, hb, hc]
          simp only [padeBinom_zero, Nat.mul_one, padeBinom]
          rw [Int.pow_succ z i]; grind
        have hlast : ((padeBinom (s + 2 - 0 - 1 + p) p * padeBinom (p + 0 - p) 0 : Nat) : Int) * z ^ p * z =
            (padeBinom (s + 1 + p) p : Int) * z ^ (p + 1) := by
          have : s + 2 - 0 - 1 + p = s + 1 + p := by omega
          rw [this, padeBinom_zero, Nat.mul_one, Int.pow_succ z p]; grind
        omega
      have hpow : (1 - z) ^ (s + 2) = (1 - z) * (1 - z) ^ (s + 1) := by
        rw [Int.pow_succ]; grind
      have hT : padeT (s + 2) p 0 z = padeT (s + 1) p 0 z - (padeBinom (s + 1 + p) p : Int) * (1 - z) ^ (s + 1) := by
        unfold padeT
        have hsub1 : s + 2 - 0 = (s + 1) + 1 := by omega
        have hsub2 : s + 1 - 0 = s + 1 := by omega
        rw [hsub1, hsub2, sumRange_succ]
        have hmid : sumRange (s + 1) (fun i => ((padeBinom (p + i) p * padeBinom (s + 2 - 1 - i) 0 : Nat) : Int) * (1 - z) ^ i) =
            sumRange (s + 1) (fun i => ((padeBinom (p + i) p * padeBinom (s + 1 - 1 - i) 0 : Nat) : Int) * (1 - z) ^ i) := by
          apply sumRange_congr; intro i _; simp [padeBinom_zero]
        rw [hmid]
        have hlast : ((padeBinom (p + (s + 1)) p * padeBinom (s + 2 - 1 - (s + 1)) 0 : Nat) : Int) =
            (padeBinom (s + 1 + p) p : Int) := by
          rw [padeBinom_zero, Nat.mul_one, Nat.add_comm]
        rw [hlast]
        have hm1 : (-1 : Int) ^ (0 + 1) = -1 := rfl
        rw [hm1]; grind
      have hih := ih (by omega)
      calc padeP (s + 2) p 0 z * (1 - z) ^ (s + 2) - 1
          = (padeP (s + 2) p 0 z * (1 - z)) * (1 - z) ^ (s + 1) - 1 := by rw [hpow]; grind
        _ = (padeP (s + 1) p 0 z - (padeBinom (s + 1 + p) p : Int) * z ^ (p + 1)) * (1 - z) ^ (s + 1) - 1 := by rw [hstepP]
        _ = (padeP (s + 1) p 0 z * (1 - z) ^ (s + 1) - 1) -
            z ^ (p + 1) * ((padeBinom (s + 1 + p) p : Int) * (1 - z) ^ (s + 1)) := by grind
        _ = z ^ (p + 1) * padeT (s + 1) p 0 z -
            z ^ (p + 1) * ((padeBinom (s + 1 + p) p : Int) * (1 - z) ^ (s + 1)) := by rw [hih]
        _ = z ^ (p + 1) * padeT (s + 2) p 0 z := by rw [hT, Int.mul_sub]

/-- Base case `p = 0` of the exact Padé identity. -/
private theorem pade_identity_p0 (s q : Nat) (hq : q < s) (z : Int) :
    padeP s 0 q z * (1 - z) ^ s - padeQ s 0 q z = z ^ (q + 1) * padeT s 0 q z := by
  have hP0 : ∀ m, q < m → padeP m 0 q z = 1 := by
    intro m _; simp [padeP, sumRange, padeBinom_zero, padeBinom_self]
  rw [hP0 s hq, Int.one_mul]
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases hqs : q = s
    · subst hqs
      rw [one_sub_pow (q + 1) z, sumRange_succ]
      have hQ : padeQ (q + 1) 0 q z =
          sumRange (q + 1) (fun k => (-1 : Int) ^ k * (padeBinom (q + 1) k : Int) * z ^ k) := by
        unfold padeQ
        apply sumRange_congr; intro k _
        rw [Nat.add_zero, padeBinom_zero, Nat.mul_one]
      have hT : padeT (q + 1) 0 q z = (-1 : Int) ^ (q + 1) := by
        unfold padeT
        have hsub : q + 1 - q = 1 := by omega
        rw [hsub]
        simp [sumRange, padeBinom_self]
      rw [hQ, hT, padeBinom_self]; grind
    · have hqlt : q < s := by omega
      have hih := ih hqlt
      have hstepQ : padeQ (s + 1) 0 q z =
          (1 - z) * padeQ s 0 q z - (-1 : Int) ^ (q + 1) * (padeBinom s q : Int) * z ^ (q + 1) := by
        unfold padeQ
        have hsimp : ∀ m, sumRange (q + 1) (fun k => (-1 : Int) ^ k * ((padeBinom (m + 0) k * padeBinom (0 + q - k) 0 : Nat) : Int) * z ^ k) =
            sumRange (q + 1) (fun k => (-1 : Int) ^ k * (padeBinom m k : Int) * z ^ k) := by
          intro m; apply sumRange_congr; intro k _; rw [Nat.add_zero, padeBinom_zero, Nat.mul_one]
        rw [hsimp (s + 1), hsimp s]
        rw [Int.sub_mul, Int.one_mul, ← sumRange_mul_left]
        rw [sumRange_succ_shift q (fun k => (-1 : Int) ^ k * (padeBinom (s + 1) k : Int) * z ^ k)]
        rw [sumRange_succ_shift q (fun k => (-1 : Int) ^ k * (padeBinom s k : Int) * z ^ k)]
        rw [sumRange_succ q (fun k => z * ((-1 : Int) ^ k * (padeBinom s k : Int) * z ^ k))]
        have h0 : (-1 : Int) ^ 0 * (padeBinom (s + 1) 0 : Int) * z ^ 0 =
            (-1 : Int) ^ 0 * (padeBinom s 0 : Int) * z ^ 0 := by simp [padeBinom_zero]
        have hmid : sumRange q (fun i => (-1 : Int) ^ (i + 1) * (padeBinom (s + 1) (i + 1) : Int) * z ^ (i + 1)) =
            sumRange q (fun i => (-1 : Int) ^ (i + 1) * (padeBinom s (i + 1) : Int) * z ^ (i + 1)) -
            sumRange q (fun i => z * ((-1 : Int) ^ i * (padeBinom s i : Int) * z ^ i)) := by
          rw [← sumRange_sub]
          apply sumRange_congr; intro i _
          simp only [padeBinom]
          rw [Int.pow_succ (-1) i, Int.pow_succ z i]; grind
        have hlast : z * ((-1 : Int) ^ q * (padeBinom s q : Int) * z ^ q) =
            -((-1 : Int) ^ (q + 1) * (padeBinom s q : Int) * z ^ (q + 1)) := by
          rw [Int.pow_succ (-1) q, Int.pow_succ z q]; grind
        omega
      have hstepT : padeT (s + 1) 0 q z =
          (-1 : Int) ^ (q + 1) * (padeBinom s q : Int) + (1 - z) * padeT s 0 q z := by
        unfold padeT
        have hsub : s + 1 - q = (s - q) + 1 := by omega
        rw [hsub, sumRange_succ_shift, Int.mul_add]
        congr 1
        · simp [padeBinom_zero]
        · rw [show (1 - z) * ((-1 : Int) ^ (q + 1) * sumRange (s - q)
              (fun i => ((padeBinom (0 + i) 0 * padeBinom (s - 1 - i) q : Nat) : Int) * (1 - z) ^ i)) =
              (-1 : Int) ^ (q + 1) * ((1 - z) * sumRange (s - q)
              (fun i => ((padeBinom (0 + i) 0 * padeBinom (s - 1 - i) q : Nat) : Int) * (1 - z) ^ i)) by grind]
          congr 1
          rw [← sumRange_mul_left]
          apply sumRange_congr; intro i _
          have hs1 : s + 1 - 1 - (i + 1) = s - 1 - i := by omega
          rw [hs1]
          simp only [padeBinom_zero, Nat.one_mul]
          rw [Int.pow_succ (1 - z) i]; grind
      have hpow : (1 - z) ^ (s + 1) = (1 - z) * (1 - z) ^ s := by rw [Int.pow_succ]; grind
      calc (1 - z) ^ (s + 1) - padeQ (s + 1) 0 q z
          = (1 - z) * ((1 - z) ^ s - padeQ s 0 q z) +
            (-1 : Int) ^ (q + 1) * (padeBinom s q : Int) * z ^ (q + 1) := by
              rw [hpow, hstepQ]; grind
        _ = (1 - z) * (z ^ (q + 1) * padeT s 0 q z) +
            z ^ (q + 1) * ((-1 : Int) ^ (q + 1) * (padeBinom s q : Int)) := by
              rw [hih]; grind
        _ = z ^ (q + 1) * padeT (s + 1) 0 q z := by
              rw [hstepT]; grind

/-- Pascal step for `padeP`. -/
private theorem padeP_step (s p q : Nat) (hq : q + 1 < s) (z : Int) :
    padeP s (p + 1) (q + 1) z = padeP s p (q + 1) z + padeP (s - 1) (p + 1) q z := by
  unfold padeP
  rw [sumRange_succ (p + 1) (fun j => ((padeBinom (s - (q + 1) - 1 + j) j * padeBinom (p + 1 + (q + 1) - j) (q + 1) : Nat) : Int) * z ^ j)]
  rw [sumRange_succ (p + 1) (fun j => ((padeBinom (s - 1 - q - 1 + j) j * padeBinom (p + 1 + q - j) q : Nat) : Int) * z ^ j)]
  have hmid : sumRange (p + 1) (fun j => ((padeBinom (s - (q + 1) - 1 + j) j * padeBinom (p + 1 + (q + 1) - j) (q + 1) : Nat) : Int) * z ^ j) =
      sumRange (p + 1) (fun j => ((padeBinom (s - (q + 1) - 1 + j) j * padeBinom (p + (q + 1) - j) (q + 1) : Nat) : Int) * z ^ j) +
      sumRange (p + 1) (fun j => ((padeBinom (s - 1 - q - 1 + j) j * padeBinom (p + 1 + q - j) q : Nat) : Int) * z ^ j) := by
    rw [← sumRange_add]
    apply sumRange_congr; intro j hj
    have h1 : s - 1 - q - 1 + j = s - (q + 1) - 1 + j := by omega
    have h2 : p + 1 + (q + 1) - j = (p + (q + 1) - j) + 1 := by omega
    have h3 : p + 1 + q - j = p + (q + 1) - j := by omega
    rw [h1, h2, h3]
    simp only [padeBinom]; grind
  have hlast : ((padeBinom (s - (q + 1) - 1 + (p + 1)) (p + 1) * padeBinom (p + 1 + (q + 1) - (p + 1)) (q + 1) : Nat) : Int) * z ^ (p + 1) =
      ((padeBinom (s - 1 - q - 1 + (p + 1)) (p + 1) * padeBinom (p + 1 + q - (p + 1)) q : Nat) : Int) * z ^ (p + 1) := by
    have h1 : s - 1 - q - 1 + (p + 1) = s - (q + 1) - 1 + (p + 1) := by omega
    have h2 : p + 1 + (q + 1) - (p + 1) = q + 1 := by omega
    have h3 : p + 1 + q - (p + 1) = q := by omega
    rw [h1, h2, h3, padeBinom_self, padeBinom_self]
  omega

/-- Pascal step for `padeQ`. -/
private theorem padeQ_step (s p q : Nat) (hq : q + 1 < s) (z : Int) :
    padeQ s (p + 1) (q + 1) z = padeQ s p (q + 1) z + (1 - z) * padeQ (s - 1) (p + 1) q z := by
  unfold padeQ
  rw [Int.sub_mul, Int.one_mul, ← sumRange_mul_left]
  rw [sumRange_succ_shift (q + 1) (fun k => (-1 : Int) ^ k * ((padeBinom (s + (p + 1)) k * padeBinom (p + 1 + (q + 1) - k) (p + 1) : Nat) : Int) * z ^ k)]
  rw [sumRange_succ_shift (q + 1) (fun k => (-1 : Int) ^ k * ((padeBinom (s + p) k * padeBinom (p + (q + 1) - k) p : Nat) : Int) * z ^ k)]
  rw [sumRange_succ_shift q (fun k => (-1 : Int) ^ k * ((padeBinom (s - 1 + (p + 1)) k * padeBinom (p + 1 + q - k) (p + 1) : Nat) : Int) * z ^ k)]
  rw [sumRange_succ q (fun k => z * ((-1 : Int) ^ k * ((padeBinom (s - 1 + (p + 1)) k * padeBinom (p + 1 + q - k) (p + 1) : Nat) : Int) * z ^ k))]
  have h0 : (-1 : Int) ^ 0 * ((padeBinom (s + (p + 1)) 0 * padeBinom (p + 1 + (q + 1) - 0) (p + 1) : Nat) : Int) * z ^ 0 =
      (-1 : Int) ^ 0 * ((padeBinom (s + p) 0 * padeBinom (p + (q + 1) - 0) p : Nat) : Int) * z ^ 0 +
      (-1 : Int) ^ 0 * ((padeBinom (s - 1 + (p + 1)) 0 * padeBinom (p + 1 + q - 0) (p + 1) : Nat) : Int) * z ^ 0 := by
    have h1 : p + 1 + (q + 1) - 0 = (p + q + 1) + 1 := by omega
    have h2 : p + (q + 1) - 0 = p + q + 1 := by omega
    have h3 : p + 1 + q - 0 = p + q + 1 := by omega
    rw [h1, h2, h3]
    simp only [padeBinom_zero, Nat.one_mul, Int.pow_zero, Int.one_mul, Int.mul_one, padeBinom]
    omega
  rw [sumRange_succ q (fun i => (-1 : Int) ^ (i + 1) * ((padeBinom (s + (p + 1)) (i + 1) * padeBinom (p + 1 + (q + 1) - (i + 1)) (p + 1) : Nat) : Int) * z ^ (i + 1))]
  rw [sumRange_succ q (fun i => (-1 : Int) ^ (i + 1) * ((padeBinom (s + p) (i + 1) * padeBinom (p + (q + 1) - (i + 1)) p : Nat) : Int) * z ^ (i + 1))]
  have hmid : sumRange q (fun i => (-1 : Int) ^ (i + 1) * ((padeBinom (s + (p + 1)) (i + 1) * padeBinom (p + 1 + (q + 1) - (i + 1)) (p + 1) : Nat) : Int) * z ^ (i + 1)) =
      sumRange q (fun i => (-1 : Int) ^ (i + 1) * ((padeBinom (s + p) (i + 1) * padeBinom (p + (q + 1) - (i + 1)) p : Nat) : Int) * z ^ (i + 1)) +
      sumRange q (fun i => (-1 : Int) ^ (i + 1) * ((padeBinom (s - 1 + (p + 1)) (i + 1) * padeBinom (p + 1 + q - (i + 1)) (p + 1) : Nat) : Int) * z ^ (i + 1)) -
      sumRange q (fun i => z * ((-1 : Int) ^ i * ((padeBinom (s - 1 + (p + 1)) i * padeBinom (p + 1 + q - i) (p + 1) : Nat) : Int) * z ^ i)) := by
    rw [← sumRange_add, ← sumRange_sub]
    apply sumRange_congr; intro i hi
    have hs1 : s - 1 + (p + 1) = s + p := by omega
    have hs2 : s + (p + 1) = (s + p) + 1 := by omega
    have ha : p + 1 + (q + 1) - (i + 1) = (p + q - i) + 1 := by omega
    have hb : p + (q + 1) - (i + 1) = p + q - i := by omega
    have hc : p + 1 + q - (i + 1) = p + q - i := by omega
    have hd : p + 1 + q - i = (p + q - i) + 1 := by omega
    rw [hs1, hs2, ha, hb, hc, hd]
    have hA : padeBinom ((s + p) + 1) (i + 1) = padeBinom (s + p) i + padeBinom (s + p) (i + 1) := rfl
    have hB : padeBinom ((p + q - i) + 1) (p + 1) = padeBinom (p + q - i) p + padeBinom (p + q - i) (p + 1) := rfl
    rw [hA, Int.pow_succ (-1) i, Int.pow_succ z i]
    have hnat : (padeBinom (s + p) i + padeBinom (s + p) (i + 1)) * padeBinom ((p + q - i) + 1) (p + 1) =
        padeBinom (s + p) (i + 1) * padeBinom (p + q - i) p +
        padeBinom (s + p) (i + 1) * padeBinom (p + q - i) (p + 1) +
        padeBinom (s + p) i * padeBinom ((p + q - i) + 1) (p + 1) := by
      rw [Nat.add_mul, Nat.add_comm (padeBinom (s + p) i * _)]
      congr 1; rw [hB, Nat.mul_add]
    rw [hnat]; grind
  have hlast : (-1 : Int) ^ (q + 1) * ((padeBinom (s + (p + 1)) (q + 1) * padeBinom (p + 1 + (q + 1) - (q + 1)) (p + 1) : Nat) : Int) * z ^ (q + 1) =
      (-1 : Int) ^ (q + 1) * ((padeBinom (s + p) (q + 1) * padeBinom (p + (q + 1) - (q + 1)) p : Nat) : Int) * z ^ (q + 1) -
      z * ((-1 : Int) ^ q * ((padeBinom (s - 1 + (p + 1)) q * padeBinom (p + 1 + q - q) (p + 1) : Nat) : Int) * z ^ q) := by
    have hs1 : s - 1 + (p + 1) = s + p := by omega
    have hs2 : s + (p + 1) = (s + p) + 1 := by omega
    have ha : p + 1 + (q + 1) - (q + 1) = p + 1 := by omega
    have hb : p + (q + 1) - (q + 1) = p := by omega
    have hc : p + 1 + q - q = p + 1 := by omega
    rw [hs1, hs2, ha, hb, hc, padeBinom_self, padeBinom_self, Nat.mul_one, Nat.mul_one]
    simp only [padeBinom]
    rw [Int.pow_succ (-1) q, Int.pow_succ z q]; grind
  grind

/-- Pascal step for `padeT`: `z * T(s, p+1, q+1, z) = T(s, p, q+1, z) + (1 - z) * T(s-1, p+1, q, z)`. -/
private theorem padeT_step (s p q : Nat) (hq : q + 1 < s) (z : Int) :
    z * padeT s (p + 1) (q + 1) z = padeT s p (q + 1) z + (1 - z) * padeT (s - 1) (p + 1) q z := by
  unfold padeT
  let u : Int := 1 - z
  have hsign : (-1 : Int) ^ (q + 1 + 1) = -((-1 : Int) ^ (q + 1)) := by
    rw [Int.pow_succ]; omega
  let S1 := sumRange (s - (q + 1)) (fun i => ((padeBinom (p + 1 + i) (p + 1) * padeBinom (s - 1 - i) (q + 1) : Nat) : Int) * u ^ i)
  let S2 := sumRange (s - (q + 1)) (fun i => ((padeBinom (p + i) p * padeBinom (s - 1 - i) (q + 1) : Nat) : Int) * u ^ i)
  let S3 := sumRange (s - 1 - q) (fun i => ((padeBinom (p + 1 + i) (p + 1) * padeBinom (s - 1 - 1 - i) q : Nat) : Int) * u ^ i)
  suffices hcore : (1 - u) * S1 = S2 - u * S3 by
    change z * ((-1 : Int) ^ (q + 1 + 1) * S1) =
        (-1 : Int) ^ (q + 1 + 1) * S2 + u * ((-1 : Int) ^ (q + 1) * S3)
    have hz : z = 1 - u := by dsimp [u]; omega
    rw [hz, hsign]; grind
  have hlen : s - 1 - q = s - (q + 1) := by omega
  obtain ⟨k, hk⟩ : ∃ k, s - (q + 1) = k + 1 := ⟨s - (q + 1) - 1, by omega⟩
  have hS1 : S1 = sumRange (k + 1) (fun i => ((padeBinom (p + 1 + i) (p + 1) * padeBinom (s - 1 - i) (q + 1) : Nat) : Int) * u ^ i) := by
    dsimp [S1]; rw [hk]
  have hS2 : S2 = sumRange (k + 1) (fun i => ((padeBinom (p + i) p * padeBinom (s - 1 - i) (q + 1) : Nat) : Int) * u ^ i) := by
    dsimp [S2]; rw [hk]
  have hS3 : S3 = sumRange (k + 1) (fun i => ((padeBinom (p + 1 + i) (p + 1) * padeBinom (s - 1 - 1 - i) q : Nat) : Int) * u ^ i) := by
    dsimp [S3]; rw [hlen, hk]
  rw [hS1, hS2, hS3, Int.sub_mul, Int.one_mul, ← sumRange_mul_left, ← sumRange_mul_left]
  rw [sumRange_succ_shift k (fun i => ((padeBinom (p + 1 + i) (p + 1) * padeBinom (s - 1 - i) (q + 1) : Nat) : Int) * u ^ i)]
  rw [sumRange_succ_shift k (fun i => ((padeBinom (p + i) p * padeBinom (s - 1 - i) (q + 1) : Nat) : Int) * u ^ i)]
  rw [sumRange_succ k (fun i => u * (((padeBinom (p + 1 + i) (p + 1) * padeBinom (s - 1 - i) (q + 1) : Nat) : Int) * u ^ i))]
  rw [sumRange_succ k (fun i => u * (((padeBinom (p + 1 + i) (p + 1) * padeBinom (s - 1 - 1 - i) q : Nat) : Int) * u ^ i))]
  have h0 : ((padeBinom (p + 1 + 0) (p + 1) * padeBinom (s - 1 - 0) (q + 1) : Nat) : Int) * u ^ 0 =
      ((padeBinom (p + 0) p * padeBinom (s - 1 - 0) (q + 1) : Nat) : Int) * u ^ 0 := by
    simp [padeBinom_self]
  have hlast : u * (((padeBinom (p + 1 + k) (p + 1) * padeBinom (s - 1 - k) (q + 1) : Nat) : Int) * u ^ k) =
      u * (((padeBinom (p + 1 + k) (p + 1) * padeBinom (s - 1 - 1 - k) q : Nat) : Int) * u ^ k) := by
    have ha : s - 1 - k = q + 1 := by omega
    have hb : s - 1 - 1 - k = q := by omega
    rw [ha, hb, padeBinom_self, padeBinom_self]
  have hmid : sumRange k (fun i => ((padeBinom (p + 1 + (i + 1)) (p + 1) * padeBinom (s - 1 - (i + 1)) (q + 1) : Nat) : Int) * u ^ (i + 1)) -
      sumRange k (fun i => u * (((padeBinom (p + 1 + i) (p + 1) * padeBinom (s - 1 - i) (q + 1) : Nat) : Int) * u ^ i)) =
      sumRange k (fun i => ((padeBinom (p + (i + 1)) p * padeBinom (s - 1 - (i + 1)) (q + 1) : Nat) : Int) * u ^ (i + 1)) -
      sumRange k (fun i => u * (((padeBinom (p + 1 + i) (p + 1) * padeBinom (s - 1 - 1 - i) q : Nat) : Int) * u ^ i)) := by
    rw [← sumRange_sub, ← sumRange_sub]
    apply sumRange_congr; intro i hi
    have ha : p + 1 + (i + 1) = (p + 1 + i) + 1 := by omega
    have hb : p + (i + 1) = p + 1 + i := by omega
    have hc : s - 1 - i = (s - 1 - (i + 1)) + 1 := by omega
    have hd : s - 1 - 1 - i = s - 1 - (i + 1) := by omega
    rw [ha, hb, hc, hd]
    have hP1 : padeBinom ((p + 1 + i) + 1) (p + 1) = padeBinom (p + 1 + i) p + padeBinom (p + 1 + i) (p + 1) := rfl
    have hP2 : padeBinom ((s - 1 - (i + 1)) + 1) (q + 1) = padeBinom (s - 1 - (i + 1)) q + padeBinom (s - 1 - (i + 1)) (q + 1) := rfl
    rw [hP1, hP2, Int.pow_succ u i]; grind
  omega

/-- **Exact Polynomial Padé Identity** for all `s, p, q` with `q < s` and all `z : Int`:
`P(s, p, q, z) * (1 - z)^s - Q(s, p, q, z) = z^(p + q + 1) * T(s, p, q, z)`. -/
private theorem pade_identity : ∀ (q s p : Nat), q < s → ∀ z : Int,
    padeP s p q z * (1 - z) ^ s - padeQ s p q z = z ^ (p + q + 1) * padeT s p q z
  | 0, s, p, hs, z => by
      simpa only [Nat.add_zero] using pade_identity_q0 s p hs z
  | q + 1, s, 0, hq, z => by
      simpa only [Nat.zero_add] using pade_identity_p0 s (q + 1) hq z
  | q + 1, s, p + 1, hq, z => by
      have ih1 := pade_identity (q + 1) s p hq z
      have ih2 := pade_identity q (s - 1) (p + 1) (by omega) z
      have hP := padeP_step s p q hq z
      have hQ := padeQ_step s p q hq z
      have hT := padeT_step s p q hq z
      have hpow : (1 - z) ^ s = (1 - z) * (1 - z) ^ (s - 1) := by
        have hs1 : s = (s - 1) + 1 := by omega
        calc (1 - z) ^ s = (1 - z) ^ ((s - 1) + 1) := by rw [← hs1]
          _ = (1 - z) ^ (s - 1) * (1 - z) := Int.pow_succ _ _
          _ = (1 - z) * (1 - z) ^ (s - 1) := Int.mul_comm _ _
      have hexp1 : p + 1 + q + 1 = p + (q + 1) + 1 := by omega
      have hexp2 : p + 1 + (q + 1) + 1 = (p + (q + 1) + 1) + 1 := by omega
      rw [hexp1] at ih2
      rw [hexp2, Int.pow_succ]
      rw [hP, hQ]
      calc (padeP s p (q + 1) z + padeP (s - 1) (p + 1) q z) * (1 - z) ^ s -
            (padeQ s p (q + 1) z + (1 - z) * padeQ (s - 1) (p + 1) q z)
          = (padeP s p (q + 1) z * (1 - z) ^ s - padeQ s p (q + 1) z) +
            (1 - z) * (padeP (s - 1) (p + 1) q z * (1 - z) ^ (s - 1) - padeQ (s - 1) (p + 1) q z) := by
              have hA : padeP (s - 1) (p + 1) q z * (1 - z) ^ s =
                  (1 - z) * (padeP (s - 1) (p + 1) q z * (1 - z) ^ (s - 1)) := by rw [hpow]; grind
              grind
        _ = z ^ (p + (q + 1) + 1) * padeT s p (q + 1) z +
            (1 - z) * (z ^ (p + (q + 1) + 1) * padeT (s - 1) (p + 1) q z) := by rw [ih1, ih2]
        _ = z ^ (p + (q + 1) + 1) * (padeT s p (q + 1) z + (1 - z) * padeT (s - 1) (p + 1) q z) := by grind
        _ = z ^ (p + (q + 1) + 1) * (z * padeT s (p + 1) (q + 1) z) := by rw [hT]
        _ = z ^ (p + (q + 1) + 1) * z * padeT s (p + 1) (q + 1) z := by grind

/- ### Section 3: Elementary proof of the exact Wronskian non-vanishing -/

/-- If `sum_{k=0}^N c_k * z^k` is divisible by `z^N` for all `z : Int`, then all lower
coefficients vanish and the sum equals `c_N * z^N` for all `z : Int`. -/
private theorem poly_dvd_pow_eq_top (N : Nat) (c : Nat → Int)
    (hdvd : ∀ z : Int, z ^ N ∣ sumRange (N + 1) (fun k => c k * z ^ k)) :
    ∀ z : Int, sumRange (N + 1) (fun k => c k * z ^ k) = c N * z ^ N := by
  have hzero : ∀ m, m ≤ N → ∀ k, k < m → c k = 0 := by
    intro m
    induction m with
    | zero => intro _ k hk; omega
    | succ m ih =>
      intro hm k hk
      by_cases hkm : k < m
      · exact ih (by omega) k hkm
      · have hkeq : k = m := by omega
        subst hkeq
        have hprev : ∀ j, j < k → c j = 0 := ih (by omega)
        have hdiv_all : ∀ z : Int, z ≠ 0 → z ∣ c k := by
          intro z hz
          have hfact : ∃ R : Int, sumRange (N + 1) (fun j => c j * z ^ j) = z ^ k * (c k + z * R) := by
            suffices haux : ∀ L, k < L → ∃ R : Int,
                sumRange L (fun j => c j * z ^ j) = z ^ k * (c k + z * R) from haux (N + 1) (by omega)
            intro L hL
            induction L with
            | zero => omega
            | succ L ihL =>
              rw [sumRange_succ]
              by_cases hLk : L = k
              · subst hLk
                have hzsum : sumRange L (fun j => c j * z ^ j) = 0 := by
                  rw [sumRange_congr L _ (fun _ => 0) (fun j hj => by rw [hprev j hj]; simp), sumRange_zero]
                exact ⟨0, by rw [hzsum]; grind⟩
              · obtain ⟨R, hR⟩ := ihL (by omega)
                have hpow : z ^ L = z ^ k * (z * z ^ (L - k - 1)) := by
                  have hle : L = k + (L - k - 1) + 1 := by omega
                  calc z ^ L = z ^ (k + (L - k - 1) + 1) := by rw [← hle]
                    _ = z ^ k * z ^ (L - k - 1) * z := by rw [Int.pow_succ, Int.pow_add]
                    _ = z ^ k * (z * z ^ (L - k - 1)) := by grind
                refine ⟨R + c L * z ^ (L - k - 1), ?_⟩
                rw [hR, hpow]; grind
          obtain ⟨R, hR⟩ := hfact
          obtain ⟨Q, hQ⟩ := hdvd z
          have hzk1 : z ^ (k + 1) ∣ z ^ N := by
            have hle : N = (k + 1) + (N - (k + 1)) := by omega
            refine ⟨z ^ (N - (k + 1)), ?_⟩
            calc z ^ N = z ^ ((k + 1) + (N - (k + 1))) := by rw [← hle]
              _ = z ^ (k + 1) * z ^ (N - (k + 1)) := Int.pow_add _ _ _
          obtain ⟨T, hT⟩ := hzk1
          have heq : z ^ k * (c k + z * R) = z ^ k * (z * (T * Q)) := by
            rw [← hR, hQ, hT, Int.pow_succ]; grind
          have hzk_ne : z ^ k ≠ 0 := by
            have hall : ∀ m : Nat, z ^ m ≠ 0 := by
              intro m
              induction m with
              | zero => simp
              | succ r ihr => rw [Int.pow_succ]; exact Int.mul_ne_zero ihr hz
            exact hall k
          have hcancel : c k + z * R = z * (T * Q) := Int.eq_of_mul_eq_mul_left hzk_ne heq
          exact ⟨T * Q - R, by grind⟩
        let z0 : Int := ((c k).natAbs + 1 : Nat)
        have hz0_ne : z0 ≠ 0 := by dsimp [z0]; omega
        obtain ⟨q0, hq0⟩ := hdiv_all z0 hz0_ne
        have habs : (c k).natAbs = z0.natAbs * q0.natAbs := by
          rw [hq0, Int.natAbs_mul]
        have hz0_abs : z0.natAbs = (c k).natAbs + 1 := by dsimp [z0]; omega
        rw [hz0_abs] at habs
        cases hq : q0.natAbs with
        | zero =>
          rw [hq, Nat.mul_zero] at habs
          exact Int.natAbs_eq_zero.mp habs
        | succ t =>
          rw [hq, Nat.mul_succ] at habs
          omega
  intro z
  rw [sumRange_succ]
  have hzsum : sumRange N (fun k => c k * z ^ k) = 0 := by
    rw [sumRange_congr N _ (fun _ => 0) (fun k hk => by rw [hzero N (Nat.le_refl N) k hk]; simp), sumRange_zero]
  rw [hzsum, Int.zero_add]

/-- Express the product of two finite polynomial sums as a single polynomial sum. -/
private theorem mul_sumRange_poly (d1 d2 : Nat) (f g : Nat → Int) (z : Int) :
    sumRange (d1 + 1) (fun i => f i * z ^ i) * sumRange (d2 + 1) (fun j => g j * z ^ j) =
    sumRange (d1 + d2 + 1) (fun k =>
      sumRange (k + 1) (fun i => (if i ≤ d1 ∧ k - i ≤ d2 then f i * g (k - i) else 0)) * z ^ k) := by
  induction d1 with
  | zero =>
    rw [Nat.zero_add d2, sumRange_succ 0, sumRange, Int.zero_add, Int.pow_zero, Int.mul_one, ← sumRange_mul_left]
    apply sumRange_congr; intro k hk
    rw [sumRange_succ_shift]
    have htail : sumRange k (fun i => if i + 1 ≤ 0 ∧ k - (i + 1) ≤ d2 then f (i + 1) * g (k - (i + 1)) else 0) = 0 := by
      rw [sumRange_congr k _ (fun _ => 0) (fun i _ => by simp), sumRange_zero]
    rw [htail, Int.add_zero]
    rw [if_pos (by omega), Nat.sub_zero]
    grind
  | succ d1 ih =>
    rw [sumRange_succ (d1 + 1), Int.add_mul, ih]
    have hstep : d1 + 1 + d2 + 1 = (d1 + d2 + 1) + 1 := by omega
    rw [hstep, sumRange_succ (d1 + d2 + 1)]
    have htop : sumRange (d1 + d2 + 1 + 1) (fun i =>
        if i ≤ d1 + 1 ∧ d1 + d2 + 1 - i ≤ d2 then f i * g (d1 + d2 + 1 - i) else 0) =
        f (d1 + 1) * g d2 := by
      have hsingle : ∀ L, d1 + 1 < L →
          sumRange L (fun i => if i ≤ d1 + 1 ∧ d1 + d2 + 1 - i ≤ d2 then f i * g (d1 + d2 + 1 - i) else 0) =
          f (d1 + 1) * g d2 := by
        intro L hL
        induction L with
        | zero => omega
        | succ L ihL =>
          rw [sumRange_succ]
          by_cases hLeq : L = d1 + 1
          · subst hLeq
            have hzero : sumRange (d1 + 1) (fun i => if i ≤ d1 + 1 ∧ d1 + d2 + 1 - i ≤ d2 then f i * g (d1 + d2 + 1 - i) else 0) = 0 := by
              rw [sumRange_congr (d1 + 1) _ (fun _ => 0) (fun i hi => by
                rw [if_neg (by omega)]), sumRange_zero]
            rw [hzero, Int.zero_add, if_pos (by omega)]
            have hsub : d1 + d2 + 1 - (d1 + 1) = d2 := by omega
            rw [hsub]
          · rw [ihL (by omega), if_neg (by omega), Int.add_zero]
      exact hsingle (d1 + d2 + 1 + 1) (by omega)
    rw [htop]
    have hextra : f (d1 + 1) * z ^ (d1 + 1) * sumRange (d2 + 1) (fun j => g j * z ^ j) =
        sumRange (d1 + d2 + 1) (fun k => (if d1 + 1 ≤ k then f (d1 + 1) * g (k - (d1 + 1)) else 0) * z ^ k) +
        f (d1 + 1) * g d2 * z ^ (d1 + d2 + 1) := by
      rw [← sumRange_mul_left, sumRange_succ d2]
      have hlast : f (d1 + 1) * z ^ (d1 + 1) * (g d2 * z ^ d2) = f (d1 + 1) * g d2 * z ^ (d1 + d2 + 1) := by
        have he : d1 + d2 + 1 = (d1 + 1) + d2 := by omega
        rw [he, Int.pow_add]; grind
      rw [hlast]; congr 1
      clear hlast htop hstep ih
      induction d2 with
      | zero =>
        rw [Nat.add_zero]
        change 0 = _
        symm
        rw [sumRange_congr (d1 + 1) _ (fun _ => 0) (fun k hk => by
          rw [if_neg (by omega)]; simp), sumRange_zero]
      | succ d2 ihd2 =>
        have hidx : d1 + (d2 + 1) + 1 = (d1 + d2 + 1) + 1 := by omega
        rw [sumRange_succ d2, hidx, sumRange_succ (d1 + d2 + 1), ihd2]
        congr 1
        have hcond : d1 + 1 ≤ d1 + d2 + 1 := by omega
        have hsub : d1 + d2 + 1 - (d1 + 1) = d2 := by omega
        simp only [hcond, ↓reduceIte, hsub]
        have he : d1 + d2 + 1 = (d1 + 1) + d2 := by omega
        rw [he, Int.pow_add]; grind
    rw [hextra]
    have hcombine :
        sumRange (d1 + d2 + 1) (fun k => sumRange (k + 1) (fun i => if i ≤ d1 ∧ k - i ≤ d2 then f i * g (k - i) else 0) * z ^ k) +
        sumRange (d1 + d2 + 1) (fun k => (if d1 + 1 ≤ k then f (d1 + 1) * g (k - (d1 + 1)) else 0) * z ^ k) =
        sumRange (d1 + d2 + 1) (fun k => sumRange (k + 1) (fun i => if i ≤ d1 + 1 ∧ k - i ≤ d2 then f i * g (k - i) else 0) * z ^ k) := by
      rw [← sumRange_add]
      apply sumRange_congr; intro k hk
      rw [← Int.add_mul]; congr 1
      have hdiff : sumRange (k + 1) (fun i => if i ≤ d1 + 1 ∧ k - i ≤ d2 then f i * g (k - i) else 0) -
          sumRange (k + 1) (fun i => if i ≤ d1 ∧ k - i ≤ d2 then f i * g (k - i) else 0) =
          (if d1 + 1 ≤ k then f (d1 + 1) * g (k - (d1 + 1)) else 0) := by
        rw [← sumRange_sub]
        have hstepi : sumRange (k + 1) (fun i =>
            (if i ≤ d1 + 1 ∧ k - i ≤ d2 then f i * g (k - i) else 0) -
            (if i ≤ d1 ∧ k - i ≤ d2 then f i * g (k - i) else 0)) =
            sumRange (k + 1) (fun i => if i = d1 + 1 then f (d1 + 1) * g (k - (d1 + 1)) else 0) := by
          apply sumRange_congr; intro i hi
          by_cases hieq : i = d1 + 1
          · subst hieq
            rw [if_pos (by omega), if_neg (by omega), if_pos rfl]
            omega
          · by_cases hilt : i ≤ d1
            · have h1 : i ≤ d1 + 1 := by omega
              simp [hieq, hilt, h1]
            · have h1 : ¬ (i ≤ d1 + 1) := by omega
              simp [hieq, hilt, h1]
        rw [hstepi]
        have hdelta : ∀ L (a : Nat) (v : Int),
            sumRange L (fun i => if i = a then v else 0) = if a < L then v else 0 := by
          intro L a v
          induction L with
          | zero => simp [sumRange]
          | succ L ihL =>
            rw [sumRange_succ, ihL]
            by_cases hLa : L = a
            · subst hLa
              have h2 : L < L + 1 := by omega
              simp [h2]
            · by_cases haL : a < L
              · have h2 : a < L + 1 := by omega
                simp [hLa, haL, h2]
              · have h2 : ¬ (a < L + 1) := by omega
                simp [hLa, haL, h2]
        rw [hdelta (k + 1) (d1 + 1) (f (d1 + 1) * g (k - (d1 + 1)))]
        by_cases h : d1 + 1 ≤ k
        · have hlt : d1 + 1 < k + 1 := by omega
          simp [h, hlt]
        · have hlt : ¬ (d1 + 1 < k + 1) := by omega
          simp [h, hlt]
      omega
    omega

/-- **Exact Closed-Form Wronskian**: for all `s, p, q` with `q < s` and all `z : Int`,
`P(s, p, q, z) * Q(s, p+1, q, z) - P(s, p+1, q, z) * Q(s, p, q, z) = (-1)^(q+1) * C(s+p-q, p+1) * C(s+p, q) * z^(p+q+1)`. -/
private theorem pade_wronskian_exact (s p q : Nat) (hq : q < s) (z : Int) :
    padeP s p q z * padeQ s (p + 1) q z - padeP s (p + 1) q z * padeQ s p q z =
    (-1 : Int) ^ (q + 1) * ((padeBinom (s + p - q) (p + 1) * padeBinom (s + p) q : Nat) : Int) * z ^ (p + q + 1) := by
  let f0 : Nat → Int := fun j => ((padeBinom (s - q - 1 + j) j * padeBinom (p + q - j) q : Nat) : Int)
  let g1 : Nat → Int := fun k => (-1 : Int) ^ k * ((padeBinom (s + (p + 1)) k * padeBinom (p + 1 + q - k) (p + 1) : Nat) : Int)
  let f1 : Nat → Int := fun j => ((padeBinom (s - q - 1 + j) j * padeBinom (p + 1 + q - j) q : Nat) : Int)
  let g0 : Nat → Int := fun k => (-1 : Int) ^ k * ((padeBinom (s + p) k * padeBinom (p + q - k) p : Nat) : Int)
  let c : Nat → Int := fun k =>
    (if k ≤ p + q then sumRange (k + 1) (fun i => if i ≤ p ∧ k - i ≤ q then f0 i * g1 (k - i) else 0) else 0) -
    sumRange (k + 1) (fun i => if i ≤ p + 1 ∧ k - i ≤ q then f1 i * g0 (k - i) else 0)
  have hW_poly : ∀ w : Int,
      padeP s p q w * padeQ s (p + 1) q w - padeP s (p + 1) q w * padeQ s p q w =
      sumRange (p + q + 1 + 1) (fun k => c k * w ^ k) := by
    intro w
    change sumRange (p + 1) (fun j => f0 j * w ^ j) * sumRange (q + 1) (fun k => g1 k * w ^ k) -
        sumRange (p + 1 + 1) (fun j => f1 j * w ^ j) * sumRange (q + 1) (fun k => g0 k * w ^ k) = _
    rw [mul_sumRange_poly p q f0 g1 w, mul_sumRange_poly (p + 1) q f1 g0 w]
    have hexp : p + 1 + q + 1 = p + q + 1 + 1 := by omega
    rw [hexp]
    have hext : sumRange (p + q + 1) (fun k => sumRange (k + 1) (fun i => if i ≤ p ∧ k - i ≤ q then f0 i * g1 (k - i) else 0) * w ^ k) =
        sumRange (p + q + 1 + 1) (fun k => (if k ≤ p + q then sumRange (k + 1) (fun i => if i ≤ p ∧ k - i ≤ q then f0 i * g1 (k - i) else 0) else 0) * w ^ k) := by
      rw [sumRange_succ (p + q + 1)]
      have hfalse : ¬ (p + q + 1 ≤ p + q) := by omega
      simp only [hfalse, ↓reduceIte, Int.zero_mul, Int.add_zero]
      apply sumRange_congr; intro k hk
      have htrue : k ≤ p + q := by omega
      simp [htrue]
    rw [hext, ← sumRange_sub]
    apply sumRange_congr; intro k _
    dsimp [c]; rw [Int.sub_mul]
  have hdvd : ∀ w : Int, w ^ (p + q + 1) ∣ sumRange (p + q + 1 + 1) (fun k => c k * w ^ k) := by
    intro w
    rw [← hW_poly w]
    have h0 := pade_identity q s p hq w
    have h1 := pade_identity q s (p + 1) hq w
    have halg : padeP s p q w * padeQ s (p + 1) q w - padeP s (p + 1) q w * padeQ s p q w =
        padeP s (p + 1) q w * (padeP s p q w * (1 - w) ^ s - padeQ s p q w) -
        padeP s p q w * (padeP s (p + 1) q w * (1 - w) ^ s - padeQ s (p + 1) q w) := by grind
    rw [halg, h0, h1]
    have hexp : p + 1 + q + 1 = (p + q + 1) + 1 := by omega
    rw [hexp, Int.pow_succ]
    refine ⟨padeP s (p + 1) q w * padeT s p q w - padeP s p q w * (w * padeT s (p + 1) q w), ?_⟩
    grind
  rw [hW_poly z, poly_dvd_pow_eq_top (p + q + 1) c hdvd z]
  have htop : c (p + q + 1) = (-1 : Int) ^ (q + 1) * ((padeBinom (s + p - q) (p + 1) * padeBinom (s + p) q : Nat) : Int) := by
    dsimp [c]
    have hfalse : ¬ (p + q + 1 ≤ p + q) := by omega
    simp only [hfalse, ↓reduceIte, Int.zero_sub]
    have hsingle : ∀ L, p + 1 < L →
        sumRange L (fun i => if i ≤ p + 1 ∧ p + q + 1 - i ≤ q then f1 i * g0 (p + q + 1 - i) else 0) =
        f1 (p + 1) * g0 q := by
      intro L hL
      induction L with
      | zero => omega
      | succ L ihL =>
        rw [sumRange_succ]
        by_cases hLeq : L = p + 1
        · subst hLeq
          have hzero : sumRange (p + 1) (fun i => if i ≤ p + 1 ∧ p + q + 1 - i ≤ q then f1 i * g0 (p + q + 1 - i) else 0) = 0 := by
            rw [sumRange_congr (p + 1) _ (fun _ => 0) (fun i hi => by
              rw [if_neg (by omega)]), sumRange_zero]
          rw [hzero, Int.zero_add, if_pos (by omega)]
          have hsub : p + q + 1 - (p + 1) = q := by omega
          rw [hsub]
        · rw [ihL (by omega), if_neg (by omega), Int.add_zero]
    rw [hsingle (p + q + 1 + 1) (by omega)]
    dsimp [f1, g0]
    have ha : s - q - 1 + (p + 1) = s + p - q := by omega
    have hb : p + 1 + q - (p + 1) = q := by omega
    have hc : p + q - q = p := by omega
    rw [ha, hb, hc]
    simp only [padeBinom_self]
    rw [Int.pow_succ (-1) q]; grind
  rw [htop]

/-- Non-vanishing Wronskian consequence: for `q < s`, `z ≠ 0`, and `α ≠ 0`,
at least one of `α * P(s, p, q, z) + β * Q(s, p, q, z)` and
`α * P(s, p+1, q, z) + β * Q(s, p+1, q, z)` is nonzero. -/
private theorem pade_linear_form_nonzero (s p q : Nat) (hq : q < s) (z α β : Int)
    (hz : z ≠ 0) (hα : α ≠ 0) :
    α * padeP s p q z + β * padeQ s p q z ≠ 0 ∨
    α * padeP s (p + 1) q z + β * padeQ s (p + 1) q z ≠ 0 := by
  by_cases h0 : α * padeP s p q z + β * padeQ s p q z ≠ 0
  · exact Or.inl h0
  · right
    intro h1
    have h0' : α * padeP s p q z + β * padeQ s p q z = 0 := by omega
    have hW := pade_wronskian_exact s p q hq z
    have hW0 : α * (padeP s p q z * padeQ s (p + 1) q z - padeP s (p + 1) q z * padeQ s p q z) = 0 := by
      have : α * (padeP s p q z * padeQ s (p + 1) q z - padeP s (p + 1) q z * padeQ s p q z) =
          (α * padeP s p q z + β * padeQ s p q z) * padeQ s (p + 1) q z -
          (α * padeP s (p + 1) q z + β * padeQ s (p + 1) q z) * padeQ s p q z := by grind
      rw [this, h0', h1]; simp
    rw [hW] at hW0
    have hne_sign : (-1 : Int) ^ (q + 1) ≠ 0 := by
      induction (q + 1) with
      | zero => simp
      | succ k ih => rw [Int.pow_succ]; exact Int.mul_ne_zero ih (by decide)
    have hne_c1 : 0 < padeBinom (s + p - q) (p + 1) := padeBinom_pos (by omega)
    have hne_c2 : 0 < padeBinom (s + p) q := padeBinom_pos (by omega)
    have hne_c : ((padeBinom (s + p - q) (p + 1) * padeBinom (s + p) q : Nat) : Int) ≠ 0 := by
      have : 0 < padeBinom (s + p - q) (p + 1) * padeBinom (s + p) q := Nat.mul_pos hne_c1 hne_c2
      omega
    have hne_z : z ^ (p + q + 1) ≠ 0 := by
      induction (p + q + 1) with
      | zero => simp
      | succ k ih => rw [Int.pow_succ]; exact Int.mul_ne_zero ih hz
    have hne_all : α * ((-1 : Int) ^ (q + 1) * ((padeBinom (s + p - q) (p + 1) * padeBinom (s + p) q : Nat) : Int) * z ^ (p + q + 1)) ≠ 0 :=
      Int.mul_ne_zero hα (Int.mul_ne_zero (Int.mul_ne_zero hne_sign hne_c) hne_z)
    exact hne_all hW0

/- ### Section 4: One-line binomial upper bounds & Catalan-Pair (`3^2 - 2^3 = 1`) 2-adic / 3-adic theorems -/

/-- Exact 3-adic Catalan-Pair divisibility (`z = 9`, `1 - z = -8 = -2^3`):
`3 ^ (2 * (p + q + 1)) ∣ (P(s, p, q, 9) * (-8)^s - Q(s, p, q, 9))`. -/
private theorem catalan_3adic_divisibility (s p q : Nat) (hq : q < s) :
    ((3 : Int) ^ (2 * (p + q + 1))) ∣ (padeP s p q 9 * (-8 : Int) ^ s - padeQ s p q 9) := by
  have h := pade_identity q s p hq 9
  have h19 : (1 - (9 : Int)) = -8 := by decide
  rw [h19] at h
  rw [h]
  have h9 : (9 : Int) ^ (p + q + 1) = (3 : Int) ^ (2 * (p + q + 1)) := by
    rw [Int.pow_mul]; rfl
  rw [h9]
  exact ⟨padeT s p q 9, rfl⟩

/-- Exact 2-adic Catalan-Pair divisibility (`z = -8`, `1 - z = 9 = 3^2`):
`2 ^ (3 * (p + q + 1)) ∣ (P(s, p, q, -8) * 9^s - Q(s, p, q, -8))`. -/
private theorem catalan_2adic_divisibility (s p q : Nat) (hq : q < s) :
    ((2 : Int) ^ (3 * (p + q + 1))) ∣ (padeP s p q (-8) * (9 : Int) ^ s - padeQ s p q (-8)) := by
  have h := pade_identity q s p hq (-8)
  have h18 : (1 - (-8 : Int)) = 9 := by decide
  rw [h18] at h
  rw [h]
  have h8 : (-8 : Int) ^ (p + q + 1) = (2 : Int) ^ (3 * (p + q + 1)) * (-1 : Int) ^ (p + q + 1) := by
    rw [show (-8 : Int) = (2 : Int) ^ 3 * (-1 : Int) by decide, Int.mul_pow, Int.pow_mul]
  rw [h8, Int.mul_assoc]
  exact ⟨(-1 : Int) ^ (p + q + 1) * padeT s p q (-8), rfl⟩

/- ### Section 5: Antihydra orbit, Even-Return Syracuse Equivalence, and Breaking `log_2(3)` -/

private def aSeq : Nat → Nat
  | 0 => 8
  | n + 1 => 3 * aSeq n / 2

private def bSeq : Nat → Int
  | 0 => 0
  | n + 1 => if aSeq n % 2 = 0 then bSeq n + 2 else bSeq n - 1

private def evCountSeq : Nat → Nat
  | 0 => 0
  | n + 1 => evCountSeq n + if aSeq n % 2 = 0 then 1 else 0

private theorem aSeq_unique (a : Nat → Nat) (a0 : a 0 = 8) (ha : ∀ n, a (n + 1) = 3 * a n / 2) :
    ∀ n, a n = aSeq n := by
  intro n
  induction n with
  | zero => exact a0
  | succ n ih => rw [ha n, ih]; rfl

private theorem bSeq_unique (a : Nat → Nat) (b : Nat → Int)
    (a0 : a 0 = 8) (ha : ∀ n, a (n + 1) = 3 * a n / 2)
    (b0 : b 0 = 0) (hb : ∀ n, b (n + 1) = if a n % 2 = 0 then b n + 2 else b n - 1) :
    ∀ n, b n = bSeq n := by
  intro n
  induction n with
  | zero => exact b0
  | succ n ih => rw [hb n, aSeq_unique a a0 ha n, ih]; rfl

private theorem bSeq_eq_3E_sub (n : Nat) : bSeq n = 3 * (evCountSeq n : Int) - (n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [bSeq, evCountSeq]
    split <;> omega

private theorem aSeq_ge_8 (n : Nat) : 8 ≤ aSeq n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [aSeq]; omega

private theorem aSeq_upper (n : Nat) : 2 ^ n * aSeq n ≤ 8 * 3 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hstep : 2 * aSeq (n + 1) ≤ 3 * aSeq n := by simp only [aSeq]; omega
    calc 2 ^ (n + 1) * aSeq (n + 1)
        = 2 ^ n * (2 * aSeq (n + 1)) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ 2 ^ n * (3 * aSeq n) := Nat.mul_le_mul_left _ hstep
      _ = 3 * (2 ^ n * aSeq n) := by ac_rfl
      _ ≤ 3 * (8 * 3 ^ n) := Nat.mul_le_mul_left 3 ih
      _ = 8 * 3 ^ (n + 1) := by rw [Nat.pow_succ]; ac_rfl

private theorem aSeq_x_step (n : Nat) :
    2 * (aSeq (n + 1) - 1) = 3 * (aSeq n - 1) + if aSeq n % 2 = 0 then 1 else 0 := by
  have h8 := aSeq_ge_8 n
  simp only [aSeq]
  split <;> omega

private def v2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, m => if m % 2 = 0 then 1 + v2Aux fuel (m / 2) else 0

private def v2 (m : Nat) : Nat := v2Aux m m

private def oddPart (m : Nat) : Nat := m / 2 ^ v2 m

private theorem v2Aux_spec : ∀ fuel m, 0 < m → m ≤ fuel →
    2 ^ v2Aux fuel m * (m / 2 ^ v2Aux fuel m) = m ∧ (m / 2 ^ v2Aux fuel m) % 2 = 1
  | 0, m, hm, hle => by omega
  | fuel + 1, m, hm, hle => by
    by_cases heven : m % 2 = 0
    · simp only [v2Aux, heven, ↓reduceIte]
      have hm2 : 0 < m / 2 := by omega
      have hle2 : m / 2 ≤ fuel := by omega
      have ih := v2Aux_spec fuel (m / 2) hm2 hle2
      have hdiv : m / 2 ^ (1 + v2Aux fuel (m / 2)) = (m / 2) / 2 ^ v2Aux fuel (m / 2) := by
        rw [Nat.add_comm 1, Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]
      rw [hdiv]
      refine ⟨?_, ih.2⟩
      rw [Nat.add_comm 1, Nat.pow_succ]
      have : 2 ^ v2Aux fuel (m / 2) * 2 * (m / 2 / 2 ^ v2Aux fuel (m / 2)) =
          2 * (2 ^ v2Aux fuel (m / 2) * (m / 2 / 2 ^ v2Aux fuel (m / 2))) := by ac_rfl
      rw [this, ih.1]; omega
    · simp only [v2Aux, heven, ↓reduceIte, Nat.pow_zero, Nat.one_mul, Nat.div_one]
      exact ⟨trivial, by omega⟩

private theorem v2_spec {m : Nat} (hm : 0 < m) :
    2 ^ v2 m * oddPart m = m ∧ oddPart m % 2 = 1 :=
  v2Aux_spec m m hm (Nat.le_refl m)

private theorem odd_run_transport : ∀ (k t u : Nat),
    aSeq t - 1 = 2 ^ k * u →
    aSeq (t + k) - 1 = 3 ^ k * u ∧ ∀ j, j < k → aSeq (t + j) % 2 = 1
  | 0, t, u, hx => by simp [hx]
  | k + 1, t, u, hx => by
    have h8 := aSeq_ge_8 t
    have hodd0 : aSeq t % 2 = 1 := by
      have h2eq : aSeq t - 1 = 2 * (2 ^ k * u) := by rw [hx, Nat.pow_succ]; ac_rfl
      omega
    have hnext : aSeq (t + 1) - 1 = 2 ^ k * (3 * u) := by
      have hs := aSeq_x_step t
      have hne : aSeq t % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte, Nat.add_zero] at hs
      rw [hx, Nat.pow_succ] at hs
      have hmul : 2 * (aSeq (t + 1) - 1) = 2 * (2 ^ k * (3 * u)) := by grind
      omega
    have ih := odd_run_transport k (t + 1) (3 * u) hnext
    refine ⟨?_, ?_⟩
    · have hidx : t + (k + 1) = (t + 1) + k := by omega
      rw [hidx, ih.1, Nat.pow_succ]; ac_rfl
    · intro j hj
      cases j with
      | zero => simpa using hodd0
      | succ j =>
        have hidx : t + (j + 1) = (t + 1) + j := by omega
        rw [hidx]; exact ih.2 j (by omega)

private def evIdx : Nat → Nat
  | 0 => 0
  | k + 1 => evIdx k + (v2 (aSeq (evIdx k + 1) - 1) + 1)

private def gap (k : Nat) : Nat := v2 (aSeq (evIdx k + 1) - 1) + 1

private def cof (k : Nat) : Nat := oddPart (aSeq (evIdx k + 1) - 1)

private theorem evIdx_succ (k : Nat) : evIdx (k + 1) = evIdx k + gap k := rfl

private theorem gap_pos (k : Nat) : 1 ≤ gap k := by dsimp [gap]; omega

private theorem cof_spec (k : Nat) :
    2 ^ (gap k - 1) * cof k = aSeq (evIdx k + 1) - 1 ∧ cof k % 2 = 1 := by
  have h8 := aSeq_ge_8 (evIdx k + 1)
  have hv := v2_spec (m := aSeq (evIdx k + 1) - 1) (by omega)
  have hsub : gap k - 1 = v2 (aSeq (evIdx k + 1) - 1) := rfl
  rw [hsub]
  exact hv

private theorem evIdx_even_and_between : ∀ k,
    aSeq (evIdx k) % 2 = 0 ∧
    (∀ j, evIdx k < j → j < evIdx (k + 1) → aSeq j % 2 = 1) ∧
    evCountSeq (evIdx k) = k := by
  intro k
  induction k with
  | zero =>
    refine ⟨by decide, ?_, rfl⟩
    intro j hj1 hj2
    have h1 : evIdx (0 + 1) = 1 := by decide
    have h0 : evIdx 0 = 0 := rfl
    omega
  | succ k ih =>
    obtain ⟨hevk, _, hEk⟩ := ih
    obtain ⟨hcx, hcodd⟩ := cof_spec k
    have htr := odd_run_transport (gap k - 1) (evIdx k + 1) (cof k) hcx.symm
    have hidx : evIdx k + 1 + (gap k - 1) = evIdx (k + 1) := by
      have hg := gap_pos k; rw [evIdx_succ]; omega
    rw [hidx] at htr
    have h8 := aSeq_ge_8 (evIdx (k + 1))
    have h3odd : (3 ^ (gap k - 1) * cof k) % 2 = 1 := by
      have h3p : ∀ m, 3 ^ m % 2 = 1 := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm => rw [Nat.pow_succ]; omega
      have h1 := h3p (gap k - 1)
      rw [Nat.mul_mod, h1, hcodd]
    have hevk1 : aSeq (evIdx (k + 1)) % 2 = 0 := by omega
    have hE_add : ∀ m, m ≤ gap k - 1 → evCountSeq (evIdx k + 1 + m) = k + 1 := by
      intro m hm
      induction m with
      | zero =>
        simp only [evCountSeq, hevk, ↓reduceIte, hEk]
      | succ m ihm =>
        rw [show evIdx k + 1 + (m + 1) = (evIdx k + 1 + m) + 1 by omega, evCountSeq]
        have hodd_m := htr.2 m (by omega)
        have hne : aSeq (evIdx k + 1 + m) % 2 ≠ 0 := by omega
        simp only [hne, ↓reduceIte, Nat.add_zero]
        exact ihm (by omega)
    have hEk1 : evCountSeq (evIdx (k + 1)) = k + 1 := by
      rw [← hidx]; exact hE_add (gap k - 1) (Nat.le_refl _)
    obtain ⟨hcx1, _⟩ := cof_spec (k + 1)
    have htr1 := odd_run_transport (gap (k + 1) - 1) (evIdx (k + 1) + 1) (cof (k + 1)) hcx1.symm
    refine ⟨hevk1, ?_, hEk1⟩
    intro j hj1 hj2
    have hj_eq : j = evIdx (k + 1) + 1 + (j - (evIdx (k + 1) + 1)) := by omega
    have hj_lt : j - (evIdx (k + 1) + 1) < gap (k + 1) - 1 := by
      have hg := gap_pos (k + 1); rw [evIdx_succ] at hj2; omega
    rw [hj_eq]
    exact htr1.2 _ hj_lt

/-- **Exact Even-Return Syracuse Equation**:
`2 ^ gap (k + 1) * cof (k + 1) = 3 ^ gap k * cof k + 1`. -/
private theorem syracuse_eq (k : Nat) :
    2 ^ gap (k + 1) * cof (k + 1) = 3 ^ gap k * cof k + 1 := by
  obtain ⟨hcx, _⟩ := cof_spec k
  obtain ⟨hcx1, _⟩ := cof_spec (k + 1)
  have htr := odd_run_transport (gap k - 1) (evIdx k + 1) (cof k) hcx.symm
  have hidx : evIdx k + 1 + (gap k - 1) = evIdx (k + 1) := by
    have hg := gap_pos k; rw [evIdx_succ]; omega
  rw [hidx] at htr
  have hevk1 := (evIdx_even_and_between (k + 1)).1
  have hs := aSeq_x_step (evIdx (k + 1))
  simp only [hevk1, ↓reduceIte] at hs
  have hg1 : gap (k + 1) = (gap (k + 1) - 1) + 1 := by have := gap_pos (k + 1); omega
  have hg0 : gap k = (gap k - 1) + 1 := by have := gap_pos k; omega
  have hp1 : 2 ^ gap (k + 1) = 2 * 2 ^ (gap (k + 1) - 1) := by
    calc 2 ^ gap (k + 1) = 2 ^ ((gap (k + 1) - 1) + 1) := by rw [← hg1]
      _ = 2 ^ (gap (k + 1) - 1) * 2 := Nat.pow_succ _ _
      _ = 2 * 2 ^ (gap (k + 1) - 1) := Nat.mul_comm _ _
  have hp0 : 3 ^ gap k = 3 * 3 ^ (gap k - 1) := by
    calc 3 ^ gap k = 3 ^ ((gap k - 1) + 1) := by rw [← hg0]
      _ = 3 ^ (gap k - 1) * 3 := Nat.pow_succ _ _
      _ = 3 * 3 ^ (gap k - 1) := Nat.mul_comm _ _
  calc 2 ^ gap (k + 1) * cof (k + 1)
      = 2 * (2 ^ (gap (k + 1) - 1) * cof (k + 1)) := by rw [hp1]; ac_rfl
    _ = 2 * (aSeq (evIdx (k + 1) + 1) - 1) := by rw [hcx1]
    _ = 3 * (aSeq (evIdx (k + 1)) - 1) + 1 := hs
    _ = 3 * (3 ^ (gap k - 1) * cof k) + 1 := by rw [htr.1]
    _ = 3 ^ gap k * cof k + 1 := by rw [hp0]; ac_rfl

/-- **Exact Positivity Height Upper Bound**:
`2 ^ evIdx (k + 1) * cof k < 24 * 3 ^ evIdx k`. -/
private theorem syracuse_height_lt (k : Nat) :
    2 ^ evIdx (k + 1) * cof k < 24 * 3 ^ evIdx k := by
  obtain ⟨hcx, _⟩ := cof_spec k
  have hup := aSeq_upper (evIdx k + 1)
  have h8 := aSeq_ge_8 (evIdx k + 1)
  have hlt : aSeq (evIdx k + 1) - 1 < aSeq (evIdx k + 1) := by omega
  have hpow : 2 ^ evIdx (k + 1) * cof k = 2 ^ (evIdx k + 1) * (aSeq (evIdx k + 1) - 1) := by
    have hg := gap_pos k
    have hexp : evIdx (k + 1) = (evIdx k + 1) + (gap k - 1) := by rw [evIdx_succ]; omega
    rw [hexp, Nat.pow_add, Nat.mul_assoc, hcx]
  rw [hpow]
  calc 2 ^ (evIdx k + 1) * (aSeq (evIdx k + 1) - 1)
      < 2 ^ (evIdx k + 1) * aSeq (evIdx k + 1) := Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos (by decide))
    _ ≤ 8 * 3 ^ (evIdx k + 1) := hup
    _ = 24 * 3 ^ evIdx k := by rw [Nat.pow_succ]; grind

private theorem evIdx_locate (n : Nat) : ∃ k, evIdx k ≤ n ∧ n < evIdx (k + 1) := by
  induction n with
  | zero =>
    refine ⟨0, by decide, ?_⟩
    have := gap_pos 0; rw [evIdx_succ, evIdx]; omega
  | succ m ihm =>
    obtain ⟨k, h1, h2⟩ := ihm
    by_cases hlt : m + 1 < evIdx (k + 1)
    · exact ⟨k, by omega, hlt⟩
    · refine ⟨k + 1, by omega, ?_⟩
      have := gap_pos (k + 1); rw [evIdx_succ]; omega

private theorem evCountSeq_mono {u v : Nat} (huv : u ≤ v) : evCountSeq u ≤ evCountSeq v := by
  induction v with
  | zero =>
    have hu : u = 0 := by omega
    rw [hu]
  | succ v ihv =>
    by_cases h : u = v + 1
    · rw [h]
    · have := ihv (by omega); simp only [evCountSeq]; split <;> omega

private theorem evIdx_mono {u v : Nat} (huv : u ≤ v) : evIdx u ≤ evIdx v := by
  induction v with
  | zero =>
    have hu : u = 0 := by omega
    rw [hu]
  | succ v ihv =>
    by_cases h : u = v + 1
    · rw [h]
    · have := ihv (by omega); have := gap_pos v; rw [evIdx_succ]; omega

/-- **Exact Even-Return Syracuse Equivalence of Antihydra**:
`(∀ n, bSeq n ≥ 0) ↔ (∀ k, evIdx k ≤ 3 * k)`. -/
private theorem antihydra_iff_syracuse_gaps :
    (∀ n, bSeq n ≥ 0) ↔ (∀ k, evIdx k ≤ 3 * k) := by
  constructor
  · intro hb k
    have h := hb (evIdx k)
    rw [bSeq_eq_3E_sub, (evIdx_even_and_between k).2.2] at h
    omega
  · intro hev n
    obtain ⟨k, h1, h2⟩ := evIdx_locate n
    rw [bSeq_eq_3E_sub]
    by_cases hne : n = evIdx k
    · subst hne
      rw [(evIdx_even_and_between k).2.2]
      have := hev k; omega
    · have hE_ge : k + 1 ≤ evCountSeq n := by
        have hstep : evCountSeq (evIdx k + 1) = k + 1 := by
          simp only [evCountSeq, (evIdx_even_and_between k).1, ↓reduceIte, (evIdx_even_and_between k).2.2]
        rw [← hstep]; exact evCountSeq_mono (by omega)
      have hk1 := hev (k + 1)
      omega

/-- Elementary single-step `65/41` upper bound from `syracuse_height_lt`:
`41 * evIdx (k + 1) ≤ 65 * evIdx k + 188`. -/
private theorem evIdx_elementary_step (k : Nat) :
    41 * evIdx (k + 1) ≤ 65 * evIdx k + 188 := by
  have hlt := syracuse_height_lt k
  have hcof : 1 ≤ cof k := by have := (cof_spec k).2; omega
  have h2 : 2 ^ evIdx (k + 1) < 24 * 3 ^ evIdx k := by
    calc 2 ^ evIdx (k + 1) = 2 ^ evIdx (k + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ 2 ^ evIdx (k + 1) * cof k := Nat.mul_le_mul_left _ hcof
      _ < 24 * 3 ^ evIdx k := hlt
  have hpow : (2 ^ evIdx (k + 1)) ^ 41 < (24 * 3 ^ evIdx k) ^ 41 :=
    Nat.pow_lt_pow_left h2 (by decide)
  have h3_41 : 3 ^ 41 < 2 ^ 65 := by decide
  have h24_41 : 24 ^ 41 < 2 ^ 188 := by decide
  have hL : (2 ^ evIdx (k + 1)) ^ 41 = 2 ^ (41 * evIdx (k + 1)) := by
    rw [← Nat.pow_mul, Nat.mul_comm]
  have hR : (24 * 3 ^ evIdx k) ^ 41 < 2 ^ (65 * evIdx k + 188) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (evIdx k) 41, Nat.pow_mul 3 41]
    have h3p : (3 ^ 41) ^ evIdx k ≤ (2 ^ 65) ^ evIdx k :=
      Nat.pow_le_pow_left (Nat.le_of_lt h3_41) _
    rw [← Nat.pow_mul 2 65 (evIdx k)] at h3p
    calc 24 ^ 41 * (3 ^ 41) ^ evIdx k
        ≤ 24 ^ 41 * 2 ^ (65 * evIdx k) := Nat.mul_le_mul_left _ h3p
      _ < 2 ^ 188 * 2 ^ (65 * evIdx k) := Nat.mul_lt_mul_of_pos_right h24_41 (Nat.pow_pos (by decide))
      _ = 2 ^ (65 * evIdx k + 188) := by rw [← Nat.pow_add, Nat.add_comm]
  rw [hL] at hpow
  have hlt2 : 2 ^ (41 * evIdx (k + 1)) < 2 ^ (65 * evIdx k + 188) := Nat.lt_trans hpow hR
  have hlt_exp : 41 * evIdx (k + 1) < 65 * evIdx k + 188 := by
    by_cases h : 41 * evIdx (k + 1) < 65 * evIdx k + 188
    · exact h
    · have hle : 65 * evIdx k + 188 ≤ 41 * evIdx (k + 1) := by omega
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hle
      omega
  omega


/- ### Bridge Lemmas (`padeBinom` ↔ `Nat.choose`, `sumRange` ↔ `List.sum`) -/

private theorem padeBinom_eq_choose (n k : Nat) : padeBinom n k = Nat.choose n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => simp only [padeBinom, Nat.choose_succ_succ, ih]

private theorem sumRange_eq_list_range_sum (n : Nat) (f : Nat → Int) :
    sumRange n f = ((List.range n).map f).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumRange_succ, ih, List.range_succ, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]

private theorem dvd_sumRange (d : Int) (n : Nat) (f : Nat → Int)
    (hf : ∀ i < n, d ∣ f i) : d ∣ sumRange n f := by
  induction n with
  | zero => exact dvd_zero d
  | succ n ih =>
    rw [sumRange_succ]
    exact Int.dvd_add (ih (fun i hi => hf i (by omega))) (hf n (by omega))

private theorem padeP_eq_list_sum (s p q : Nat) :
    padeP s p q (-8) =
      ((List.range (p + 1)).map (fun j =>
        ((Nat.choose (s - q - 1 + j) j * Nat.choose (p + q - j) q : Nat) : Int) * (-8 : Int) ^ j)).sum := by
  unfold padeP
  rw [sumRange_eq_list_range_sum]
  congr 1
  apply List.map_congr_left
  intro j _
  rw [padeBinom_eq_choose, padeBinom_eq_choose]


/- ### Section 6: Exact Pure-ℚ Beta-Integral Trinomial Bound for `P_{s,p,q}(-8)` -/

section BetaIntegral

open Polynomial

/- ### Module A: Pure-ℚ Beta-Integral Trinomial Bound for `P_{s,p,q}(-8)` -/

private noncomputable def polyInt (a b : ℚ) (f : Polynomial ℚ) : ℚ :=
  f.sum (fun k c => c * (b ^ (k + 1) - a ^ (k + 1)) / ((k + 1 : ℕ) : ℚ))

private theorem polyInt_zero (a b : ℚ) : polyInt a b 0 = 0 := by
  simp [polyInt]

private theorem polyInt_monomial (a b : ℚ) (k : ℕ) (c : ℚ) :
    polyInt a b (Polynomial.monomial k c) = c * (b ^ (k + 1) - a ^ (k + 1)) / ((k + 1 : ℕ) : ℚ) := by
  unfold polyInt
  rw [Polynomial.sum_monomial_index]
  ring

private theorem polyInt_add (a b : ℚ) (f g : Polynomial ℚ) :
    polyInt a b (f + g) = polyInt a b f + polyInt a b g := by
  unfold polyInt
  rw [Polynomial.sum_add_index]
  · intro _; ring
  · intro _ _ _; ring

private theorem polyInt_neg (a b : ℚ) (f : Polynomial ℚ) :
    polyInt a b (-f) = -polyInt a b f := by
  have h := polyInt_add a b f (-f)
  rw [add_neg_cancel, polyInt_zero] at h
  linarith

private theorem polyInt_sub (a b : ℚ) (f g : Polynomial ℚ) :
    polyInt a b (f - g) = polyInt a b f - polyInt a b g := by
  rw [sub_eq_add_neg, polyInt_add, polyInt_neg, sub_eq_add_neg]

private theorem polyInt_C_mul (a b r : ℚ) (f : Polynomial ℚ) :
    polyInt a b (C r * f) = r * polyInt a b f := by
  induction f using Polynomial.induction_on' with
  | add f g ihf ihg =>
    rw [mul_add, polyInt_add, ihf, ihg, polyInt_add, mul_add]
  | monomial k c =>
    rw [← Polynomial.monomial_zero_left, Polynomial.monomial_mul_monomial, zero_add,
        polyInt_monomial, polyInt_monomial]
    ring

private theorem polyInt_C (a b c : ℚ) : polyInt a b (C c) = c * (b - a) := by
  rw [← Polynomial.monomial_zero_left, polyInt_monomial]
  simp

private theorem polyInt_X_pow (a b : ℚ) (k : ℕ) :
    polyInt a b (X ^ k) = (b ^ (k + 1) - a ^ (k + 1)) / ((k + 1 : ℕ) : ℚ) := by
  rw [Polynomial.X_pow_eq_monomial, polyInt_monomial, one_mul]

private theorem polyInt_finset_sum {ι : Type*} (a b : ℚ) (s : Finset ι) (f : ι → Polynomial ℚ) :
    polyInt a b (∑ i ∈ s, f i) = ∑ i ∈ s, polyInt a b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyInt_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, polyInt_add, ih]

private theorem polyInt_split (a c b : ℚ) (f : Polynomial ℚ) :
    polyInt a b f = polyInt a c f + polyInt c b f := by
  induction f using Polynomial.induction_on' with
  | add f g ihf ihg =>
    rw [polyInt_add, polyInt_add, polyInt_add, ihf, ihg]; ring
  | monomial k r =>
    rw [polyInt_monomial, polyInt_monomial, polyInt_monomial]; ring

private theorem polyInt_affine (a b : ℚ) (f : Polynomial ℚ) :
    polyInt a b f = (b - a) * polyInt 0 1 (f.comp (C a + C (b - a) * X)) := by
  induction f using Polynomial.induction_on' with
  | add f g ihf ihg =>
    rw [Polynomial.add_comp, polyInt_add, polyInt_add, ihf, ihg, mul_add]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, polyInt_C_mul, polyInt_C_mul]
    have hpow : polyInt a b (X ^ k) = (b - a) * polyInt 0 1 ((C a + C (b - a) * X) ^ k) := by
      rw [polyInt_X_pow, add_pow, polyInt_finset_sum]
      have hterm : ∀ j ∈ Finset.range (k + 1),
          polyInt 0 1 ((C a) ^ j * (C (b - a) * X) ^ (k - j) * ((k.choose j : ℕ) : Polynomial ℚ)) =
          (Nat.choose k j : ℚ) * a ^ j * (b - a) ^ (k - j) / ((k - j + 1 : ℕ) : ℚ) := by
        intro j _
        have hrew : (C a) ^ j * (C (b - a) * X) ^ (k - j) * ((k.choose j : ℕ) : Polynomial ℚ) =
            C ((Nat.choose k j : ℚ) * a ^ j * (b - a) ^ (k - j)) * X ^ (k - j) := by
          rw [mul_pow, ← C_pow, ← C_pow, map_mul, map_mul, ← C_eq_natCast]
          ring
        rw [hrew, polyInt_C_mul, polyInt_X_pow]
        simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.mul_sum]
      have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      apply mul_left_cancel₀ hk1
      rw [mul_div_cancel₀ _ hk1, Finset.mul_sum]
      have hbin : ∀ j ∈ Finset.range (k + 1),
          ((k + 1 : ℕ) : ℚ) * ((b - a) * ((Nat.choose k j : ℚ) * a ^ j * (b - a) ^ (k - j) / ((k - j + 1 : ℕ) : ℚ))) =
          (Nat.choose (k + 1) j : ℚ) * a ^ j * (b - a) ^ (k + 1 - j) := by
        intro j hj
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hchoose_nat : (k + 1) * Nat.choose k j = Nat.choose (k + 1) j * (k - j + 1) := by
          have h1 := Nat.choose_mul_factorial_mul_factorial hjk
          have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ k + 1)
          have hsub1 : k + 1 - j = (k - j) + 1 := by omega
          rw [hsub1, Nat.factorial_succ (k - j), Nat.factorial_succ k] at h2
          have hpos : 0 < j.factorial * (k - j).factorial :=
            Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
          apply Nat.eq_of_mul_eq_mul_right hpos
          calc (k + 1) * Nat.choose k j * (j.factorial * (k - j).factorial)
              = (k + 1) * (Nat.choose k j * j.factorial * (k - j).factorial) := by ring
            _ = (k + 1) * k.factorial := by rw [h1]
            _ = Nat.choose (k + 1) j * j.factorial * ((k - j + 1) * (k - j).factorial) := h2.symm
            _ = Nat.choose (k + 1) j * (k - j + 1) * (j.factorial * (k - j).factorial) := by ring
        have hchoose_q : ((k + 1 : ℕ) : ℚ) * (Nat.choose k j : ℚ) =
            (Nat.choose (k + 1) j : ℚ) * ((k - j + 1 : ℕ) : ℚ) := by
          exact_mod_cast hchoose_nat
        have hsub : k + 1 - j = (k - j) + 1 := by omega
        have hden : ((k - j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        rw [hsub, pow_succ]
        field_simp [hden]
        linear_combination a ^ j * (b - a) ^ (k - j) * (b - a) * hchoose_q
      rw [Finset.sum_congr rfl hbin]
      have hfull : (a + (b - a)) ^ (k + 1) =
          ∑ j ∈ Finset.range (k + 2), a ^ j * (b - a) ^ (k + 1 - j) * (Nat.choose (k + 1) j : ℚ) :=
        add_pow a (b - a) (k + 1)
      rw [add_sub_cancel, Finset.sum_range_succ] at hfull
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one] at hfull
      have hsum_eq : ∑ j ∈ Finset.range (k + 1), (Nat.choose (k + 1) j : ℚ) * a ^ j * (b - a) ^ (k + 1 - j) =
          ∑ j ∈ Finset.range (k + 1), a ^ j * (b - a) ^ (k + 1 - j) * (Nat.choose (k + 1) j : ℚ) := by
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hsum_eq]
      linarith
    rw [hpow]; ring

private theorem polyInt_beta (A B : ℕ) :
    polyInt 0 1 (X ^ A * (1 - X) ^ B) =
      ((A.factorial * B.factorial : ℕ) : ℚ) / (((A + B + 1).factorial : ℕ) : ℚ) := by
  induction B generalizing A with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, mul_one, add_zero]
    rw [polyInt_X_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    rw [Nat.factorial_succ]
    push_cast
    have hA : (A.factorial : ℚ) ≠ 0 := by positivity
    field_simp [hA]
  | succ B ih =>
    have hsplit : (X : Polynomial ℚ) ^ A * (1 - X) ^ (B + 1) =
        (X : Polynomial ℚ) ^ A * (1 - X) ^ B - (X : Polynomial ℚ) ^ (A + 1) * (1 - X) ^ B := by
      rw [pow_succ (1 - X), pow_succ X]; ring
    rw [hsplit, polyInt_sub, ih A, ih (A + 1)]
    have h1 : A + (B + 1) + 1 = (A + B + 1) + 1 := by omega
    have h2 : A + 1 + B + 1 = (A + B + 1) + 1 := by omega
    rw [h1, h2, Nat.factorial_succ (A + B + 1), Nat.factorial_succ A, Nat.factorial_succ B]
    push_cast
    have hden : ((A + B + 1).factorial : ℚ) ≠ 0 := by positivity
    have hden2 : ((A + B + 1 : ℕ) + 1 : ℚ) ≠ 0 := by positivity
    field_simp [hden, hden2]
    ring

private inductive BernNonneg : Polynomial ℚ → Prop
  | term (c : ℚ) (hc : 0 ≤ c) (a b : ℕ) : BernNonneg (C c * X ^ a * (1 - X) ^ b)
  | add {f g : Polynomial ℚ} : BernNonneg f → BernNonneg g → BernNonneg (f + g)

private theorem BernNonneg_zero : BernNonneg 0 := by
  have h : (0 : Polynomial ℚ) = C 0 * X ^ 0 * (1 - X) ^ 0 := by simp
  rw [h]
  exact BernNonneg.term 0 (le_refl _) 0 0

private theorem BernNonneg_mul {f g : Polynomial ℚ} (hf : BernNonneg f) (hg : BernNonneg g) :
    BernNonneg (f * g) := by
  induction hf with
  | term c1 hc1 a1 b1 =>
    induction hg with
    | term c2 hc2 a2 b2 =>
      have h : (C c1 * X ^ a1 * (1 - X) ^ b1) * (C c2 * X ^ a2 * (1 - X) ^ b2) =
          C (c1 * c2) * X ^ (a1 + a2) * (1 - X) ^ (b1 + b2) := by
        rw [map_mul, pow_add, pow_add]; ring
      rw [h]
      exact BernNonneg.term (c1 * c2) (mul_nonneg hc1 hc2) (a1 + a2) (b1 + b2)
    | add _ _ ih1 ih2 =>
      rw [mul_add]; exact BernNonneg.add ih1 ih2
  | add _ _ ih1 ih2 =>
    rw [add_mul]; exact BernNonneg.add ih1 ih2

private theorem BernNonneg_pow {f : Polynomial ℚ} (hf : BernNonneg f) (n : ℕ) :
    BernNonneg (f ^ n) := by
  induction n with
  | zero =>
    have h : (1 : Polynomial ℚ) = C 1 * X ^ 0 * (1 - X) ^ 0 := by simp
    rw [pow_zero, h]; exact BernNonneg.term 1 (by norm_num) 0 0
  | succ n ih =>
    rw [pow_succ]; exact BernNonneg_mul ih hf

private theorem BernNonneg_C {c : ℚ} (hc : 0 ≤ c) : BernNonneg (C c) := by
  have h : C c = C c * X ^ 0 * (1 - X) ^ 0 := by simp
  rw [h]; exact BernNonneg.term c hc 0 0

private theorem BernNonneg_X : BernNonneg X := by
  have h : (X : Polynomial ℚ) = C 1 * X ^ 1 * (1 - X) ^ 0 := by simp
  rw [h]; exact BernNonneg.term 1 (by norm_num) 1 0

private theorem BernNonneg_one_sub_X : BernNonneg (1 - X) := by
  have h : (1 - X : Polynomial ℚ) = C 1 * X ^ 0 * (1 - X) ^ 1 := by simp
  rw [h]; exact BernNonneg.term 1 (by norm_num) 0 1

private theorem BernNonneg_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ)
    (h : ∀ i ∈ s, BernNonneg (f i)) : BernNonneg (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [BernNonneg_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact BernNonneg.add (h i (Finset.mem_insert_self i s))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem BernNonneg_polyInt_nonneg {f : Polynomial ℚ} (hf : BernNonneg f) :
    0 ≤ polyInt 0 1 f := by
  induction hf with
  | term c hc a b =>
    rw [mul_assoc, polyInt_C_mul, polyInt_beta]
    exact mul_nonneg hc (by positivity)
  | add _ _ ih1 ih2 =>
    rw [polyInt_add]; linarith

private theorem BernNonneg_binom_sub {f g : Polynomial ℚ} (hf : BernNonneg f) (hg : BernNonneg g)
    (n k : ℕ) (hk : k ≤ n) :
    BernNonneg ((f + g) ^ n - C (Nat.choose n k : ℚ) * f ^ k * g ^ (n - k)) := by
  have hpow : (f + g) ^ n = ∑ j ∈ Finset.range (n + 1), C (Nat.choose n j : ℚ) * f ^ j * g ^ (n - j) := by
    rw [add_pow]
    apply Finset.sum_congr rfl
    intro j _
    rw [C_eq_natCast]; ring
  have hk_mem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  rw [hpow, ← Finset.add_sum_erase _ _ hk_mem, add_sub_cancel_left]
  apply BernNonneg_sum
  intro j _
  exact BernNonneg_mul (BernNonneg_mul (BernNonneg_C (Nat.cast_nonneg _)) (BernNonneg_pow hf j))
    (BernNonneg_pow hg (n - j))

private theorem BernNonneg_trinom_sub {f g h : Polynomial ℚ}
    (hf : BernNonneg f) (hg : BernNonneg g) (hh : BernNonneg h) (A B C_ : ℕ) :
    BernNonneg ((f + g + h) ^ (A + B + C_) -
      C ((Nat.choose (A + B + C_) A * Nat.choose (B + C_) B : ℕ) : ℚ) * f ^ A * g ^ B * h ^ C_) := by
  have h1 := BernNonneg_binom_sub hf (BernNonneg.add hg hh) (A + B + C_) A (by omega)
  have h2 := BernNonneg_binom_sub hg hh (B + C_) B (by omega)
  have hsub1 : A + B + C_ - A = B + C_ := by omega
  have hsub2 : B + C_ - B = C_ := by omega
  rw [hsub1] at h1
  rw [hsub2] at h2
  have h2m := BernNonneg_mul (BernNonneg_mul (BernNonneg_C (Nat.cast_nonneg (Nat.choose (A + B + C_) A)))
    (BernNonneg_pow hf A)) h2
  have hcomb := BernNonneg.add h1 h2m
  have heq :
      ((f + (g + h)) ^ (A + B + C_) - C (Nat.choose (A + B + C_) A : ℚ) * f ^ A * (g + h) ^ (B + C_)) +
      C (Nat.choose (A + B + C_) A : ℚ) * f ^ A *
        ((g + h) ^ (B + C_) - C (Nat.choose (B + C_) B : ℚ) * g ^ B * h ^ C_) =
      (f + g + h) ^ (A + B + C_) -
        C ((Nat.choose (A + B + C_) A * Nat.choose (B + C_) B : ℕ) : ℚ) * f ^ A * g ^ B * h ^ C_ := by
    push_cast
    rw [map_mul]
    ring
  rw [← heq]
  exact hcomb

private theorem padeP_eq_beta_polyInt (s p q : ℕ) (hq : q < s) :
    (((List.range (p + 1)).map (fun j =>
      ((Nat.choose (s - q - 1 + j) j * Nat.choose (p + q - j) q : ℕ) : ℤ) * (-8 : ℤ) ^ j)).sum : ℚ) =
    ((s + p : ℕ) : ℚ) * ((Nat.choose (s + p - 1) (s - q - 1) * Nat.choose (p + q) q : ℕ) : ℚ) *
      polyInt 0 1 (X ^ (s - q - 1) * (1 - X) ^ q * (1 - 9 * X) ^ p) := by
  have h19 : (1 - 9 * X : Polynomial ℚ) = (1 - X) + (C (-8) * X) := by
    rw [map_neg, map_ofNat]; ring
  rw [h19, add_pow]
  have hmul : (X : Polynomial ℚ) ^ (s - q - 1) * (1 - X) ^ q *
      ∑ j ∈ Finset.range (p + 1), (1 - X : Polynomial ℚ) ^ j * (C (-8 : ℚ) * X) ^ (p - j) * ((p.choose j : ℕ) : Polynomial ℚ) =
      ∑ j ∈ Finset.range (p + 1),
        C ((Nat.choose p j : ℚ) * (-8 : ℚ) ^ j) * X ^ (s - q - 1 + j) * (1 - X) ^ (p + q - j) := by
    rw [Finset.mul_sum]
    rw [← Finset.sum_range_reflect (fun j =>
      (X : Polynomial ℚ) ^ (s - q - 1) * (1 - X) ^ q * ((1 - X) ^ j * (C (-8 : ℚ) * X) ^ (p - j) * ((p.choose j : ℕ) : Polynomial ℚ))) (p + 1)]
    apply Finset.sum_congr rfl
    intro j hj
    have hjp : j ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub1 : p + 1 - 1 - j = p - j := by omega
    have hsub2 : p - (p - j) = j := by omega
    rw [hsub1, hsub2, Nat.choose_symm hjp, mul_pow, ← C_pow, map_mul, ← C_eq_natCast,
        pow_add (X : Polynomial ℚ), show p + q - j = q + (p - j) by omega, pow_add (1 - X : Polynomial ℚ)]
    ring
  rw [hmul, polyInt_finset_sum]
  have hterms : ∀ j ∈ Finset.range (p + 1),
      polyInt 0 1 (C ((Nat.choose p j : ℚ) * (-8 : ℚ) ^ j) * X ^ (s - q - 1 + j) * (1 - X) ^ (p + q - j)) =
      (Nat.choose p j : ℚ) * (-8 : ℚ) ^ j *
        ((((s - q - 1 + j).factorial * (p + q - j).factorial : ℕ) : ℚ) / (((s + p).factorial : ℕ) : ℚ)) := by
    intro j hj
    have hjp : j ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [mul_assoc, polyInt_C_mul, polyInt_beta]
    have hidx : (s - q - 1 + j) + (p + q - j) + 1 = s + p := by omega
    rw [hidx]
  rw [Finset.sum_congr rfl hterms, Finset.mul_sum]
  have hlist_sum : (((List.range (p + 1)).map (fun j =>
      ((Nat.choose (s - q - 1 + j) j * Nat.choose (p + q - j) q : ℕ) : ℤ) * (-8 : ℤ) ^ j)).sum : ℚ) =
      ∑ j ∈ Finset.range (p + 1),
        ((Nat.choose (s - q - 1 + j) j * Nat.choose (p + q - j) q : ℕ) : ℚ) * (-8 : ℚ) ^ j := by
    have haux : ∀ (n : ℕ) (f : ℕ → ℤ),
        ((((List.range n).map f).sum : ℤ) : ℚ) = ∑ j ∈ Finset.range n, (f j : ℚ) := by
      intro n f
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
            Int.cast_add, ih, Finset.sum_range_succ]
    rw [haux]
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    rfl
  rw [hlist_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjp : j ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hfac_nat :
      (Nat.choose (s - q - 1 + j) j * Nat.choose (p + q - j) q) * (s + p).factorial =
      ((s + p) * (Nat.choose (s + p - 1) (s - q - 1) * Nat.choose (p + q) q)) *
        (Nat.choose p j * ((s - q - 1 + j).factorial * (p + q - j).factorial)) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show j ≤ s - q - 1 + j by omega)
    rw [Nat.add_sub_cancel] at h1
    have h2 := Nat.choose_mul_factorial_mul_factorial (show q ≤ p + q - j by omega)
    rw [show p + q - j - q = p - j by omega] at h2
    have h3 := Nat.choose_mul_factorial_mul_factorial (show s - q - 1 ≤ s + p - 1 by omega)
    rw [show s + p - 1 - (s - q - 1) = p + q by omega] at h3
    have h4 := Nat.choose_mul_factorial_mul_factorial (show q ≤ p + q by omega)
    rw [Nat.add_sub_cancel] at h4
    have h5 := Nat.choose_mul_factorial_mul_factorial hjp
    have h6 : (s + p).factorial = (s + p) * (s + p - 1).factorial := by
      have hpos : s + p = (s + p - 1) + 1 := by omega
      conv_lhs => rw [hpos, Nat.factorial_succ]
      rw [← hpos]
    have hnz : 0 < (s - q - 1).factorial * q.factorial * p.factorial * j.factorial * (p - j).factorial := by
      positivity
    apply Nat.eq_of_mul_eq_mul_right hnz
    calc (Nat.choose (s - q - 1 + j) j * Nat.choose (p + q - j) q) * (s + p).factorial *
          ((s - q - 1).factorial * q.factorial * p.factorial * j.factorial * (p - j).factorial)
        = (Nat.choose (s - q - 1 + j) j * j.factorial * (s - q - 1).factorial) *
          (Nat.choose (p + q - j) q * q.factorial * (p - j).factorial) *
          (s + p) * (s + p - 1).factorial * p.factorial := by rw [h6]; ring
      _ = (s - q - 1 + j).factorial * (p + q - j).factorial *
          (s + p) * (s + p - 1).factorial * p.factorial := by rw [h1, h2]
      _ = (s + p) * (Nat.choose (s + p - 1) (s - q - 1) * (s - q - 1).factorial * (p + q).factorial) *
          (s - q - 1 + j).factorial * (p + q - j).factorial * p.factorial := by rw [h3]; ring
      _ = (s + p) * Nat.choose (s + p - 1) (s - q - 1) * (s - q - 1).factorial *
          (Nat.choose (p + q) q * q.factorial * p.factorial) *
          (s - q - 1 + j).factorial * (p + q - j).factorial *
          (Nat.choose p j * j.factorial * (p - j).factorial) := by rw [h4, h5]; ring
      _ = ((s + p) * (Nat.choose (s + p - 1) (s - q - 1) * Nat.choose (p + q) q)) *
          (Nat.choose p j * ((s - q - 1 + j).factorial * (p + q - j).factorial)) *
          ((s - q - 1).factorial * q.factorial * p.factorial * j.factorial * (p - j).factorial) := by ring
  have hfac_q :
      ((Nat.choose (s - q - 1 + j) j * Nat.choose (p + q - j) q : ℕ) : ℚ) * ((s + p).factorial : ℚ) =
      ((s + p : ℕ) : ℚ) * ((Nat.choose (s + p - 1) (s - q - 1) * Nat.choose (p + q) q : ℕ) : ℚ) *
        ((Nat.choose p j : ℚ) * (((s - q - 1 + j).factorial * (p + q - j).factorial : ℕ) : ℚ)) := by
    exact_mod_cast hfac_nat
  have hden : ((s + p).factorial : ℚ) ≠ 0 := by positivity
  apply mul_right_cancel₀ hden
  calc ((Nat.choose (s - q - 1 + j) j * Nat.choose (p + q - j) q : ℕ) : ℚ) * (-8 : ℚ) ^ j * ((s + p).factorial : ℚ)
      = (((Nat.choose (s - q - 1 + j) j * Nat.choose (p + q - j) q : ℕ) : ℚ) * ((s + p).factorial : ℚ)) * (-8 : ℚ) ^ j := by ring
    _ = (((s + p : ℕ) : ℚ) * ((Nat.choose (s + p - 1) (s - q - 1) * Nat.choose (p + q) q : ℕ) : ℚ) *
          ((Nat.choose p j : ℚ) * (((s - q - 1 + j).factorial * (p + q - j).factorial : ℕ) : ℚ))) * (-8 : ℚ) ^ j := by rw [hfac_q]
    _ = ((s + p : ℕ) : ℚ) * ((Nat.choose (s + p - 1) (s - q - 1) * Nat.choose (p + q) q : ℕ) : ℚ) *
          ((Nat.choose p j : ℚ) * (-8 : ℚ) ^ j *
            ((((s - q - 1 + j).factorial * (p + q - j).factorial : ℕ) : ℚ) / ((s + p).factorial : ℚ))) *
          ((s + p).factorial : ℚ) := by field_simp [hden]

/-- **Public Theorem 1 (Exact Pure-`ℚ` Beta-Integral Trinomial Bound for `P_{s,p,q}(-8)`)**:
For every `q < s`, `p`, and positive integers `u, w ≥ 1` satisfying the `[0, 1/9]` tail dominance
condition `2^(s + p - 1) * (u^(s - q - 1) * (u + 9*w)^q * w^p) ≤ 10^(s - q - 1) * (u + 8*w)^(s + p - 1)`,
the alternating Pade numerator `P_{s,p,q}(-8)` obeys the exact Beta-integral trinomial bound
`|P_{s,p,q}(-8)| * (u^(s - q - 1) * (u + 9*w)^q * w^p) ≤ (s + p) * (u + 8*w)^(s + p - 1)`. -/
theorem pade_beta_integral_trinomial_bound
    (s p q u w : ℕ) (hq : q < s) (hu : 1 ≤ u) (hw : 1 ≤ w)
    (hdom : 2 ^ (s + p - 1) * (u ^ (s - q - 1) * (u + 9 * w) ^ q * w ^ p) ≤
            10 ^ (s - q - 1) * (u + 8 * w) ^ (s + p - 1)) :
    ((List.range (p + 1)).map (fun j =>
      ((Nat.choose (s - q - 1 + j) j * Nat.choose (p + q - j) q : ℕ) : ℤ) * (-8 : ℤ) ^ j)).sum.natAbs *
      (u ^ (s - q - 1) * (u + 9 * w) ^ q * w ^ p) ≤
    (s + p) * (u + 8 * w) ^ (s + p - 1) := by
  set A := s - q - 1
  set B := q
  set C_ := p
  have hN : A + B + C_ = s + p - 1 := by omega
  set M_coeff : ℕ := Nat.choose (A + B + C_) A * Nat.choose (B + C_) B
  have hM_eq : M_coeff = Nat.choose (s + p - 1) (s - q - 1) * Nat.choose (p + q) q := by
    dsimp [M_coeff, A, B, C_]; rw [hN, add_comm p q]
  set F : Polynomial ℚ := X ^ A * (1 - X) ^ B * (1 - 9 * X) ^ C_
  have hP_eq := padeP_eq_beta_polyInt s p q hq
  rw [← hM_eq] at hP_eq
  -- Split [0, 1] = [0, 1/9] + [1/9, 1]
  have hsplit := polyInt_split 0 (1 / 9 : ℚ) 1 F
  -- Bound on [1/9, 1]: substitute x = 1/9 + (8/9) * X
  have hright :
      (M_coeff : ℚ) * ((u : ℚ) ^ A * ((u + 9 * w : ℕ) : ℚ) ^ B * (w : ℚ) ^ C_) *
        |polyInt (1 / 9 : ℚ) 1 F| ≤
      (8 / 9 : ℚ) * ((u + 8 * w : ℕ) : ℚ) ^ (A + B + C_) := by
    have hneg : F = C ((-1 : ℚ) ^ C_) * (X ^ A * (1 - X) ^ B * (9 * X - 1) ^ C_) := by
      dsimp [F]
      have h19 : (1 - 9 * X : Polynomial ℚ) = C (-1 : ℚ) * (9 * X - 1) := by
        rw [map_neg, map_one]; ring
      rw [h19, mul_pow, ← C_pow]; ring
    rw [hneg, polyInt_C_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [polyInt_affine (1 / 9 : ℚ) 1]
    set g1 : Polynomial ℚ := C (u : ℚ) * (C (1 / 9 : ℚ) * (1 - X) + X)
    set g2 : Polynomial ℚ := C ((u + 9 * w : ℕ) : ℚ) * (C (8 / 9 : ℚ) * (1 - X))
    set g3 : Polynomial ℚ := C (w : ℚ) * (C (8 : ℚ) * X)
    have hg1 : BernNonneg g1 :=
      BernNonneg_mul (BernNonneg_C (Nat.cast_nonneg u))
        (BernNonneg.add (BernNonneg_mul (BernNonneg_C (by norm_num)) BernNonneg_one_sub_X) BernNonneg_X)
    have hg2 : BernNonneg g2 :=
      BernNonneg_mul (BernNonneg_C (Nat.cast_nonneg _))
        (BernNonneg_mul (BernNonneg_C (by norm_num)) BernNonneg_one_sub_X)
    have hg3 : BernNonneg g3 :=
      BernNonneg_mul (BernNonneg_C (Nat.cast_nonneg w))
        (BernNonneg_mul (BernNonneg_C (by norm_num)) BernNonneg_X)
    have hcomp_eq :
        C ((u : ℚ) ^ A * ((u + 9 * w : ℕ) : ℚ) ^ B * (w : ℚ) ^ C_) *
          ((X : Polynomial ℚ) ^ A * (1 - X) ^ B * (9 * X - 1) ^ C_).comp (C (1 / 9 : ℚ) + C (1 - 1 / 9 : ℚ) * X) =
        g1 ^ A * g2 ^ B * g3 ^ C_ := by
      simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.one_comp,
        Polynomial.X_comp, Polynomial.ofNat_comp, map_mul, map_pow]
      have hsub1 : (C (1 / 9 : ℚ) + C (1 - 1 / 9 : ℚ) * X : Polynomial ℚ) = C (1 / 9 : ℚ) * (1 - X) + X := by
        have h89 : (1 - 1 / 9 : ℚ) = 8 / 9 := by norm_num
        rw [h89]
        have : (C (1 / 9 : ℚ) + C (8 / 9 : ℚ) * X : Polynomial ℚ) =
            C (1 / 9 : ℚ) * (1 - X) + C (1 / 9 + 8 / 9 : ℚ) * X := by
          rw [map_add]; ring
        rw [this]; norm_num
      have hsub2 : (1 - (C (1 / 9 : ℚ) + C (1 - 1 / 9 : ℚ) * X) : Polynomial ℚ) = C (8 / 9 : ℚ) * (1 - X) := by
        have h89 : (1 - 1 / 9 : ℚ) = 8 / 9 := by norm_num
        rw [h89]
        have h1 : (1 : Polynomial ℚ) = C (1 / 9 : ℚ) + C (8 / 9 : ℚ) := by
          rw [← map_add]; norm_num
        conv_lhs => rw [h1]
        ring
      have hsub3 : ((9 : Polynomial ℚ) * (C (1 / 9 : ℚ) + C (1 - 1 / 9 : ℚ) * X) - 1 : Polynomial ℚ) = C (8 : ℚ) * X := by
        have h9 : (9 : Polynomial ℚ) = C (9 : ℚ) := (map_ofNat C 9).symm
        rw [h9, mul_add, ← mul_assoc, ← map_mul, ← map_mul]
        norm_num
      have h9c : (↑(9 : ℕ) : Polynomial ℚ) = (9 : Polynomial ℚ) := by norm_num
      rw [h9c, hsub2, hsub3, hsub1]
      dsimp [g1, g2, g3]
      simp only [mul_pow, ← C_pow]
      ring
    have hsum_g : g1 + g2 + g3 = C (((u + 8 * w : ℕ) : ℚ)) := by
      dsimp [g1, g2, g3]
      push_cast
      rw [map_add, map_mul, map_add, map_mul]
      have h1 : C (u : ℚ) * (C (1 / 9 : ℚ) * (1 - X) + X) +
          (C (u : ℚ) + C 9 * C (w : ℚ)) * (C (8 / 9 : ℚ) * (1 - X)) +
          C (w : ℚ) * (C 8 * X) =
          C (u : ℚ) * (C (1 / 9 + 8 / 9 : ℚ) * (1 - X) + X) +
          C (w : ℚ) * (C (9 * (8 / 9) : ℚ) * (1 - X) + C 8 * X) := by
        simp only [map_add, map_mul]; ring
      rw [h1]
      norm_num
      ring
    have htr := BernNonneg_trinom_sub hg1 hg2 hg3 A B C_
    rw [hsum_g, ← C_pow] at htr
    have hint_ge := BernNonneg_polyInt_nonneg htr
    rw [polyInt_sub, polyInt_C, sub_zero, mul_one] at hint_ge
    have hprod_nn : BernNonneg (g1 ^ A * g2 ^ B * g3 ^ C_) :=
      BernNonneg_mul (BernNonneg_mul (BernNonneg_pow hg1 A) (BernNonneg_pow hg2 B)) (BernNonneg_pow hg3 C_)
    have hcomp_nn : 0 ≤ polyInt 0 1 (((X : Polynomial ℚ) ^ A * (1 - X) ^ B * (9 * X - 1) ^ C_).comp (C (1 / 9 : ℚ) + C (1 - 1 / 9 : ℚ) * X)) := by
      have hmul_nn := BernNonneg_polyInt_nonneg hprod_nn
      rw [← hcomp_eq, polyInt_C_mul] at hmul_nn
      have hcpos : (0 : ℚ) < (u : ℚ) ^ A * ((u + 9 * w : ℕ) : ℚ) ^ B * (w : ℚ) ^ C_ := by positivity
      exact nonneg_of_mul_nonneg_right hmul_nn hcpos
    rw [abs_of_nonneg (mul_nonneg (by norm_num) hcomp_nn)]
    have hint_eq : polyInt 0 1 (C (M_coeff : ℚ) * g1 ^ A * g2 ^ B * g3 ^ C_) =
        (M_coeff : ℚ) * ((u : ℚ) ^ A * ((u + 9 * w : ℕ) : ℚ) ^ B * (w : ℚ) ^ C_) *
          polyInt 0 1 (((X : Polynomial ℚ) ^ A * (1 - X) ^ B * (9 * X - 1) ^ C_).comp (C (1 / 9 : ℚ) + C (1 - 1 / 9 : ℚ) * X)) := by
      have h1 : C (M_coeff : ℚ) * g1 ^ A * g2 ^ B * g3 ^ C_ = C (M_coeff : ℚ) * (g1 ^ A * g2 ^ B * g3 ^ C_) := by ring
      rw [h1, ← hcomp_eq, polyInt_C_mul, polyInt_C_mul]; ring
    rw [hint_eq] at hint_ge
    have h89 : (1 - 1 / 9 : ℚ) = 8 / 9 := by norm_num
    rw [h89]
    nlinarith
  -- Bound on [0, 1/9]: substitute x = (1/9) * X
  have hleft :
      (M_coeff : ℚ) * ((10 : ℚ) ^ A) * |polyInt 0 (1 / 9 : ℚ) F| ≤
      (1 / 9 : ℚ) * (2 : ℚ) ^ (A + B + C_) := by
    rw [polyInt_affine 0 (1 / 9 : ℚ)]
    set h1 : Polynomial ℚ := C (10 : ℚ) * (C (1 / 9 : ℚ) * X)
    set h2 : Polynomial ℚ := C (8 / 9 : ℚ) * X + (1 - X)
    set h3 : Polynomial ℚ := 1 - X
    have hh1 : BernNonneg h1 :=
      BernNonneg_mul (BernNonneg_C (by norm_num)) (BernNonneg_mul (BernNonneg_C (by norm_num)) BernNonneg_X)
    have hh2 : BernNonneg h2 :=
      BernNonneg.add (BernNonneg_mul (BernNonneg_C (by norm_num)) BernNonneg_X) BernNonneg_one_sub_X
    have hh3 : BernNonneg h3 := BernNonneg_one_sub_X
    have hcomp_eq :
        C ((10 : ℚ) ^ A) * F.comp (C 0 + C (1 / 9 - 0 : ℚ) * X) = h1 ^ A * h2 ^ B * h3 ^ C_ := by
      dsimp [F]
      simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.one_comp,
        Polynomial.X_comp, Polynomial.ofNat_comp, map_zero, zero_add, sub_zero]
      have hs1 : (1 - C (1 / 9 : ℚ) * X : Polynomial ℚ) = C (8 / 9 : ℚ) * X + (1 - X) := by
        have : C (1 / 9 : ℚ) + C (8 / 9 : ℚ) = (1 : Polynomial ℚ) := by rw [← map_add]; norm_num
        linear_combination -X * this
      have hs2 : (1 - (9 : Polynomial ℚ) * (C (1 / 9 : ℚ) * X) : Polynomial ℚ) = 1 - X := by
        have h9 : (9 : Polynomial ℚ) = C (9 : ℚ) := (map_ofNat C 9).symm
        rw [h9, ← mul_assoc, ← map_mul]; norm_num
      have h9c : (↑(9 : ℕ) : Polynomial ℚ) = (9 : Polynomial ℚ) := by norm_num
      rw [h9c, hs1, hs2]
      dsimp [h1, h2, h3]
      simp only [mul_pow, ← C_pow]
      ring
    have hsum_h : h1 + h2 + h3 = C (2 : ℚ) := by
      dsimp [h1, h2, h3]
      rw [← mul_assoc, ← map_mul]
      have h2eq : (2 : Polynomial ℚ) = C (2 : ℚ) := (map_ofNat C 2).symm
      have : C (10 * (1 / 9) : ℚ) + C (8 / 9 : ℚ) = (2 : Polynomial ℚ) := by rw [← map_add, h2eq]; norm_num
      rw [← h2eq]
      linear_combination X * this
    have htr := BernNonneg_trinom_sub hh1 hh2 hh3 A B C_
    rw [hsum_h, ← C_pow] at htr
    have hint_ge := BernNonneg_polyInt_nonneg htr
    rw [polyInt_sub, polyInt_C, sub_zero, mul_one] at hint_ge
    have hprod_nn : BernNonneg (h1 ^ A * h2 ^ B * h3 ^ C_) :=
      BernNonneg_mul (BernNonneg_mul (BernNonneg_pow hh1 A) (BernNonneg_pow hh2 B)) (BernNonneg_pow hh3 C_)
    have hcomp_nn : 0 ≤ polyInt 0 1 (F.comp (C 0 + C (1 / 9 - 0 : ℚ) * X)) := by
      have hmul_nn := BernNonneg_polyInt_nonneg hprod_nn
      rw [← hcomp_eq, polyInt_C_mul] at hmul_nn
      exact nonneg_of_mul_nonneg_right hmul_nn (by positivity)
    rw [abs_of_nonneg (mul_nonneg (by norm_num) hcomp_nn)]
    have hint_eq : polyInt 0 1 (C (M_coeff : ℚ) * h1 ^ A * h2 ^ B * h3 ^ C_) =
        (M_coeff : ℚ) * (10 : ℚ) ^ A * polyInt 0 1 (F.comp (C 0 + C (1 / 9 - 0 : ℚ) * X)) := by
      have h1' : C (M_coeff : ℚ) * h1 ^ A * h2 ^ B * h3 ^ C_ = C (M_coeff : ℚ) * (h1 ^ A * h2 ^ B * h3 ^ C_) := by ring
      rw [h1', ← hcomp_eq, polyInt_C_mul, polyInt_C_mul]; ring
    rw [hint_eq] at hint_ge
    nlinarith
  -- Combine via hdom
  have hdom_q : (2 : ℚ) ^ (A + B + C_) * ((u : ℚ) ^ A * ((u + 9 * w : ℕ) : ℚ) ^ B * (w : ℚ) ^ C_) ≤
      (10 : ℚ) ^ A * ((u + 8 * w : ℕ) : ℚ) ^ (A + B + C_) := by
    rw [hN]; exact_mod_cast hdom
  have hleft_scaled :
      (M_coeff : ℚ) * ((u : ℚ) ^ A * ((u + 9 * w : ℕ) : ℚ) ^ B * (w : ℚ) ^ C_) *
        |polyInt 0 (1 / 9 : ℚ) F| ≤
      (1 / 9 : ℚ) * ((u + 8 * w : ℕ) : ℚ) ^ (A + B + C_) := by
    have h10 : (0 : ℚ) < (10 : ℚ) ^ A := by positivity
    have h1 : (10 : ℚ) ^ A * ((M_coeff : ℚ) * ((u : ℚ) ^ A * ((u + 9 * w : ℕ) : ℚ) ^ B * (w : ℚ) ^ C_) *
        |polyInt 0 (1 / 9 : ℚ) F|) ≤
        (10 : ℚ) ^ A * ((1 / 9 : ℚ) * ((u + 8 * w : ℕ) : ℚ) ^ (A + B + C_)) := by
      calc (10 : ℚ) ^ A * ((M_coeff : ℚ) * ((u : ℚ) ^ A * ((u + 9 * w : ℕ) : ℚ) ^ B * (w : ℚ) ^ C_) *
            |polyInt 0 (1 / 9 : ℚ) F|)
          = ((u : ℚ) ^ A * ((u + 9 * w : ℕ) : ℚ) ^ B * (w : ℚ) ^ C_) *
            ((M_coeff : ℚ) * (10 : ℚ) ^ A * |polyInt 0 (1 / 9 : ℚ) F|) := by ring
        _ ≤ ((u : ℚ) ^ A * ((u + 9 * w : ℕ) : ℚ) ^ B * (w : ℚ) ^ C_) *
            ((1 / 9 : ℚ) * (2 : ℚ) ^ (A + B + C_)) :=
            mul_le_mul_of_nonneg_left hleft (by positivity)
        _ = (1 / 9 : ℚ) * ((2 : ℚ) ^ (A + B + C_) * ((u : ℚ) ^ A * ((u + 9 * w : ℕ) : ℚ) ^ B * (w : ℚ) ^ C_)) := by ring
        _ ≤ (1 / 9 : ℚ) * ((10 : ℚ) ^ A * ((u + 8 * w : ℕ) : ℚ) ^ (A + B + C_)) :=
            mul_le_mul_of_nonneg_left hdom_q (by norm_num)
        _ = (10 : ℚ) ^ A * ((1 / 9 : ℚ) * ((u + 8 * w : ℕ) : ℚ) ^ (A + B + C_)) := by ring
    exact le_of_mul_le_mul_left h1 h10
  have htri : |polyInt 0 1 F| ≤ |polyInt 0 (1 / 9 : ℚ) F| + |polyInt (1 / 9 : ℚ) 1 F| := by
    rw [hsplit]; exact abs_add_le _ _
  have hP_abs :
      (((List.range (p + 1)).map (fun j =>
        ((Nat.choose (s - q - 1 + j) j * Nat.choose (p + q - j) q : ℕ) : ℤ) * (-8 : ℤ) ^ j)).sum.natAbs : ℚ) *
        ((u : ℚ) ^ A * ((u + 9 * w : ℕ) : ℚ) ^ B * (w : ℚ) ^ C_) ≤
      ((s + p : ℕ) : ℚ) * ((u + 8 * w : ℕ) : ℚ) ^ (A + B + C_) := by
    set S_int : ℤ := ((List.range (p + 1)).map (fun j =>
      ((Nat.choose (s - q - 1 + j) j * Nat.choose (p + q - j) q : ℕ) : ℤ) * (-8 : ℤ) ^ j)).sum
    have habs_cast : (S_int.natAbs : ℚ) = |(S_int : ℚ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    rw [habs_cast, hP_eq, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    have hsum_bd : (M_coeff : ℚ) * ((u : ℚ) ^ A * ((u + 9 * w : ℕ) : ℚ) ^ B * (w : ℚ) ^ C_) * |polyInt 0 1 F| ≤
        ((u + 8 * w : ℕ) : ℚ) ^ (A + B + C_) := by
      calc (M_coeff : ℚ) * ((u : ℚ) ^ A * ((u + 9 * w : ℕ) : ℚ) ^ B * (w : ℚ) ^ C_) * |polyInt 0 1 F|
          ≤ (M_coeff : ℚ) * ((u : ℚ) ^ A * ((u + 9 * w : ℕ) : ℚ) ^ B * (w : ℚ) ^ C_) *
            (|polyInt 0 (1 / 9 : ℚ) F| + |polyInt (1 / 9 : ℚ) 1 F|) :=
            mul_le_mul_of_nonneg_left htri (by positivity)
        _ = (M_coeff : ℚ) * ((u : ℚ) ^ A * ((u + 9 * w : ℕ) : ℚ) ^ B * (w : ℚ) ^ C_) * |polyInt 0 (1 / 9 : ℚ) F| +
            (M_coeff : ℚ) * ((u : ℚ) ^ A * ((u + 9 * w : ℕ) : ℚ) ^ B * (w : ℚ) ^ C_) * |polyInt (1 / 9 : ℚ) 1 F| := by ring
        _ ≤ (1 / 9 : ℚ) * ((u + 8 * w : ℕ) : ℚ) ^ (A + B + C_) +
            (8 / 9 : ℚ) * ((u + 8 * w : ℕ) : ℚ) ^ (A + B + C_) := add_le_add hleft_scaled hright
        _ = ((u + 8 * w : ℕ) : ℚ) ^ (A + B + C_) := by ring
    calc ((s + p : ℕ) : ℚ) * (M_coeff : ℚ) * |polyInt 0 1 F| *
          ((u : ℚ) ^ A * ((u + 9 * w : ℕ) : ℚ) ^ B * (w : ℚ) ^ C_)
        = ((s + p : ℕ) : ℚ) * ((M_coeff : ℚ) * ((u : ℚ) ^ A * ((u + 9 * w : ℕ) : ℚ) ^ B * (w : ℚ) ^ C_) * |polyInt 0 1 F|) := by ring
      _ ≤ ((s + p : ℕ) : ℚ) * ((u + 8 * w : ℕ) : ℚ) ^ (A + B + C_) :=
          mul_le_mul_of_nonneg_left hsum_bd (Nat.cast_nonneg _)
  rw [hN] at hP_abs
  exact_mod_cast hP_abs

end BetaIntegral


/- ### Section 7: Prime-Power Kummer Multiplicity and Elementary Binomial Odd-Divisor Theorems -/

/- ### Module B: Prime-Power Kummer Multiplicity & Universal 4-Term Binomial Odd Divisor -/

private def carryBit (s p q M : ℕ) : ℕ :=
  if (s - q - 1) / M + p / M + q / M + 2 ≤ (s + p) / M then 1 else 0

private def carryBit0 (s p q M : ℕ) : ℕ :=
  if (s - q) / M + p / M + q / M + 2 ≤ (s + p) / M then 1 else 0

private def carryCount (l s p q : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (s + p), carryBit s p q (l ^ (m + 1))

private def carryCount0 (l s p q : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (s + p), carryBit0 s p q (l ^ (m + 1))

private theorem carryBit_iff_mod (s p q M : ℕ) (hq : q < s) (hM : 0 < M) :
    (s - q - 1) / M + p / M + q / M + 2 ≤ (s + p) / M ↔
    2 * M - 1 ≤ (s - q - 1) % M + p % M + q % M := by
  have h1 := Nat.div_add_mod (s - q - 1) M
  have h2 := Nat.div_add_mod p M
  have h3 := Nat.div_add_mod q M
  have h4 := Nat.div_add_mod (s + p) M
  have hm := Nat.mod_lt (s + p) hM
  have hsum : (s - q - 1) + p + q + 1 = s + p := by omega
  constructor
  · intro hle
    have hmul : M * ((s - q - 1) / M + p / M + q / M + 2) ≤ M * ((s + p) / M) :=
      Nat.mul_le_mul_left M hle
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at hmul
    omega
  · intro hmod
    by_contra hlt
    have hge : (s + p) / M + 1 ≤ (s - q - 1) / M + p / M + q / M + 2 := by omega
    have hmul : M * ((s + p) / M + 1) ≤ M * ((s - q - 1) / M + p / M + q / M + 2) :=
      Nat.mul_le_mul_left M hge
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one] at hmul
    omega

private theorem div_add_le_choose_carry (a b M : ℕ) (hM : 0 < M) :
    a / M + b / M ≤ (a + b) / M ∧
    ((a + b) / M = a / M + b / M + if M ≤ a % M + b % M then 1 else 0) := by
  have ha := Nat.div_add_mod a M
  have hb := Nat.div_add_mod b M
  have hma := Nat.mod_lt a hM
  have hmb := Nat.mod_lt b hM
  by_cases hc : M ≤ a % M + b % M
  · have hmul : M * (a / M + b / M + 1) = M * (a / M) + M * (b / M) + M := by ring
    have heq : a + b = M * (a / M + b / M + 1) + (a % M + b % M - M) := by omega
    have hdiv : (a + b) / M = a / M + b / M + 1 := by
      rw [heq, Nat.mul_add_div hM, Nat.div_eq_of_lt (by omega : a % M + b % M - M < M), Nat.add_zero]
    rw [if_pos hc]
    exact ⟨by omega, hdiv⟩
  · have hmul : M * (a / M + b / M) = M * (a / M) + M * (b / M) := by ring
    have heq : a + b = M * (a / M + b / M) + (a % M + b % M) := by omega
    have hdiv : (a + b) / M = a / M + b / M := by
      rw [heq, Nat.mul_add_div hM, Nat.div_eq_of_lt (by omega : a % M + b % M < M), Nat.add_zero]
    rw [if_neg hc]
    exact ⟨by omega, hdiv⟩

private theorem padicValNat_factorial_eq_sum_range (l : ℕ) [Fact l.Prime] (n N : ℕ) (hN : n ≤ N) :
    padicValNat l n.factorial = ∑ m ∈ Finset.range N, n / l ^ (m + 1) := by
  have hl : 1 < l := (Fact.out : l.Prime).one_lt
  have hlog : Nat.log l n < N + 1 := by
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have : Nat.log l n < n := Nat.log_lt_self l (by omega)
      omega
  have h := padicValNat_factorial (p := l) (n := n) (b := N + 1) hlog
  rw [h]
  have hsum_shift : ∀ K : ℕ, ∑ i ∈ Finset.Ico 1 (K + 1), n / l ^ i = ∑ m ∈ Finset.range K, n / l ^ (m + 1) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      have hins : Finset.Ico 1 (K + 1 + 1) = insert (K + 1) (Finset.Ico 1 (K + 1)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : K + 1 ∉ Finset.Ico 1 (K + 1) := by simp
      rw [hins, Finset.sum_insert hnot, ih, Finset.sum_range_succ, Nat.add_comm]
  exact hsum_shift N

private theorem padicValNat_choose_eq_sum (l : ℕ) [Fact l.Prime] (a b N : ℕ) (hN : a + b ≤ N) :
    padicValNat l (Nat.choose (a + b) a) =
      ∑ m ∈ Finset.range N, ((a + b) / l ^ (m + 1) - a / l ^ (m + 1) - b / l ^ (m + 1)) := by
  have hfac := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at hfac
  have hpos_c : Nat.choose (a + b) a ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (Nat.le_add_right a b))
  have hpos_a : a.factorial ≠ 0 := Nat.factorial_ne_zero a
  have hpos_b : b.factorial ≠ 0 := Nat.factorial_ne_zero b
  have hval : padicValNat l (a + b).factorial =
      padicValNat l (Nat.choose (a + b) a) + padicValNat l a.factorial + padicValNat l b.factorial := by
    rw [← hfac, padicValNat.mul (mul_ne_zero hpos_c hpos_a) hpos_b, padicValNat.mul hpos_c hpos_a]
  have hsum_ab := padicValNat_factorial_eq_sum_range l (a + b) N hN
  have hsum_a := padicValNat_factorial_eq_sum_range l a N (by omega)
  have hsum_b := padicValNat_factorial_eq_sum_range l b N (by omega)
  have hsum_add :
      (∑ m ∈ Finset.range N, ((a + b) / l ^ (m + 1) - a / l ^ (m + 1) - b / l ^ (m + 1))) +
      (∑ m ∈ Finset.range N, a / l ^ (m + 1)) +
      (∑ m ∈ Finset.range N, b / l ^ (m + 1)) =
      ∑ m ∈ Finset.range N, (a + b) / l ^ (m + 1) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    have hM : 0 < l ^ (m + 1) := Nat.pow_pos (Fact.out : l.Prime).pos
    have hle := (div_add_le_choose_carry a b (l ^ (m + 1)) hM).1
    omega
  omega

private theorem sub_mod_cases' (x y M : ℕ) (hM : 0 < M) (hyx : y ≤ x) :
    (y % M ≤ x % M → (x - y) % M = x % M - y % M) ∧
    (x % M < y % M → (x - y) % M = M + x % M - y % M) := by
  have hx := Nat.div_add_mod x M
  have hy := Nat.div_add_mod y M
  have hxm := Nat.mod_lt x hM
  have hym := Nat.mod_lt y hM
  constructor
  · intro hle
    have hdiv : y / M ≤ x / M := Nat.div_le_div_right hyx
    have heq : x - y = M * (x / M - y / M) + (x % M - y % M) := by
      have : M * (x / M - y / M) + M * (y / M) = M * (x / M) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hdiv]
      omega
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  · intro hlt
    have hdiv : y / M < x / M := by
      by_contra hge
      have : x / M ≤ y / M := by omega
      have : M * (x / M) ≤ M * (y / M) := Nat.mul_le_mul_left M this
      omega
    have heq : x - y = M * (x / M - y / M - 1) + (M + x % M - y % M) := by
      have h1 : M * (x / M - y / M - 1) + M = M * (x / M - y / M) := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
      have h2 : M * (x / M - y / M) + M * (y / M) = M * (x / M) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hdiv)]
      omega
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

private theorem carryBit_le_P_term (s p q j M : ℕ) (hq : q < s) (hj : j ≤ p) (hM : 2 ≤ M) :
    carryBit s p q M ≤
      ((s - q - 1 + j) / M - (s - q - 1) / M - j / M) +
      ((p + q - j) / M - (p - j) / M - q / M) := by
  have hMpos : 0 < M := by omega
  unfold carryBit
  split_ifs with hc
  · have hmod := (carryBit_iff_mod s p q M hq hMpos).mp hc
    have h1 := (div_add_le_choose_carry (s - q - 1) j M hMpos).2
    have hadd : p + q - j = (p - j) + q := by omega
    have h2 := (div_add_le_choose_carry (p - j) q M hMpos).2
    rw [hadd]
    have hsub := sub_mod_cases' p j M hMpos hj
    have hJ : j % M < M := Nat.mod_lt j hMpos
    have hu : (s - q - 1) % M < M := Nat.mod_lt _ hMpos
    have hv : p % M < M := Nat.mod_lt _ hMpos
    have hw : q % M < M := Nat.mod_lt _ hMpos
    by_cases hc1 : M ≤ (s - q - 1) % M + j % M
    · rw [if_pos hc1] at h1; omega
    · have hc2 : M ≤ (p - j) % M + q % M := by
        by_cases hJv : j % M ≤ p % M
        · rw [hsub.1 hJv]; omega
        · rw [hsub.2 (by omega)]; omega
      rw [if_pos hc2] at h2; omega
  · exact Nat.zero_le _

private theorem carryBit_le_Q_term (s p q k M : ℕ) (hq : q < s) (hk : k ≤ q) (hM : 2 ≤ M) :
    carryBit s p q M ≤
      ((s + p) / M - (s + p - k) / M - k / M) +
      ((p + q - k) / M - p / M - (q - k) / M) := by
  have hMpos : 0 < M := by omega
  unfold carryBit
  split_ifs with hc
  · have hmod := (carryBit_iff_mod s p q M hq hMpos).mp hc
    have hsp_add : s + p = (s + p - k) + k := by omega
    have h1 := (div_add_le_choose_carry (s + p - k) k M hMpos).2
    rw [← hsp_add] at h1
    have hpq_add : p + q - k = p + (q - k) := by omega
    have h2 := (div_add_le_choose_carry p (q - k) M hMpos).2
    rw [← hpq_add] at h2
    have hu : (s - q - 1) % M < M := Nat.mod_lt _ hMpos
    have hv : p % M < M := Nat.mod_lt _ hMpos
    have hw : q % M < M := Nat.mod_lt _ hMpos
    have hK : k % M < M := Nat.mod_lt _ hMpos
    have hsp_eq : s + p = (s - q - 1) + p + q + 1 := by omega
    have hT_eq : (s + p) % M = (s - q - 1) % M + p % M + q % M + 1 - 2 * M := by
      have hm1 : ((s - q - 1) + p + q + 1) % M = ((s - q - 1) % M + p % M + q % M + 1) % M := by
        simp only [Nat.add_mod, Nat.mod_mod]
      rw [hsp_eq, hm1]
      have h2m : (s - q - 1) % M + p % M + q % M + 1 = M * 2 + ((s - q - 1) % M + p % M + q % M + 1 - 2 * M) := by omega
      conv_lhs => rw [h2m]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hsub_sp := sub_mod_cases' (s + p) k M hMpos (by omega)
    have hsub_q := sub_mod_cases' q k M hMpos hk
    by_cases hTK : (s + p) % M < k % M
    · have hc1 : M ≤ (s + p - k) % M + k % M := by rw [hsub_sp.2 hTK]; omega
      rw [if_pos hc1] at h1; omega
    · have hc2 : M ≤ p % M + (q - k) % M := by
        by_cases hKw : k % M ≤ q % M
        · rw [hsub_q.1 hKw]; omega
        · rw [hsub_q.2 (by omega)]; omega
      rw [if_pos hc2] at h2; omega
  · exact Nat.zero_le _

private theorem pade_kummer_prime_power_divisor_aux (s p q l : ℕ) (hq : q < s) (hl : Nat.Prime l) :
    (∀ j ≤ p, l ^ carryCount l s p q ∣ Nat.choose (s - q - 1 + j) j * Nat.choose (p + q - j) q) ∧
    (∀ k ≤ q, l ^ carryCount l s p q ∣ Nat.choose (s + p) k * Nat.choose (p + q - k) p) := by
  have : Fact l.Prime := ⟨hl⟩
  have hl2 : 2 ≤ l := hl.two_le
  constructor
  · intro j hj
    have hpos1 : Nat.choose (s - q - 1 + j) j ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
    have hpos2 : Nat.choose (p + q - j) q ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
    rw [padicValNat_dvd_iff_le (mul_ne_zero hpos1 hpos2), padicValNat.mul hpos1 hpos2]
    have hv1 : padicValNat l (Nat.choose (s - q - 1 + j) j) =
        ∑ m ∈ Finset.range (s + p), ((s - q - 1 + j) / l ^ (m + 1) - (s - q - 1) / l ^ (m + 1) - j / l ^ (m + 1)) := by
      have hsymm : Nat.choose (s - q - 1 + j) j = Nat.choose ((s - q - 1) + j) (s - q - 1) := by
        rw [Nat.choose_symm_add]
      rw [hsymm]
      exact padicValNat_choose_eq_sum l (s - q - 1) j (s + p) (by omega)
    have hv2 : padicValNat l (Nat.choose (p + q - j) q) =
        ∑ m ∈ Finset.range (s + p), ((p + q - j) / l ^ (m + 1) - (p - j) / l ^ (m + 1) - q / l ^ (m + 1)) := by
      have hadd : p + q - j = (p - j) + q := by omega
      rw [hadd, ← Nat.choose_symm_add]
      exact padicValNat_choose_eq_sum l (p - j) q (s + p) (by omega)
    rw [hv1, hv2, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro m _
    have hM2 : 2 ≤ l ^ (m + 1) := by
      calc 2 ≤ l := hl2
        _ = l ^ 1 := (pow_one l).symm
        _ ≤ l ^ (m + 1) := Nat.pow_le_pow_right hl.pos (by omega)
    exact carryBit_le_P_term s p q j (l ^ (m + 1)) hq hj hM2
  · intro k hk
    have hpos1 : Nat.choose (s + p) k ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
    have hpos2 : Nat.choose (p + q - k) p ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
    rw [padicValNat_dvd_iff_le (mul_ne_zero hpos1 hpos2), padicValNat.mul hpos1 hpos2]
    have hv1 : padicValNat l (Nat.choose (s + p) k) =
        ∑ m ∈ Finset.range (s + p), ((s + p) / l ^ (m + 1) - (s + p - k) / l ^ (m + 1) - k / l ^ (m + 1)) := by
      have hadd : s + p = (s + p - k) + k := by omega
      have h := padicValNat_choose_eq_sum l (s + p - k) k (s + p) (by omega)
      rw [← hadd] at h
      rw [← Nat.choose_symm (by omega : k ≤ s + p)]
      exact h
    have hv2 : padicValNat l (Nat.choose (p + q - k) p) =
        ∑ m ∈ Finset.range (s + p), ((p + q - k) / l ^ (m + 1) - p / l ^ (m + 1) - (q - k) / l ^ (m + 1)) := by
      have hadd : p + q - k = p + (q - k) := by omega
      have h := padicValNat_choose_eq_sum l p (q - k) (s + p) (by omega)
      rw [← hadd] at h
      exact h
    rw [hv1, hv2, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro m _
    have hM2 : 2 ≤ l ^ (m + 1) := by
      calc 2 ≤ l := hl2
        _ = l ^ 1 := (pow_one l).symm
        _ ≤ l ^ (m + 1) := Nat.pow_le_pow_right hl.pos (by omega)
    exact carryBit_le_Q_term s p q k (l ^ (m + 1)) hq hk hM2

-- Universal 3-line {U, U, 2t} floor inequality (Case A: s = U + 2t, p = U, q = 2t, scaled by r)!
private theorem floor_ineq_caseA (U t r M : ℕ) (hM : 0 < M) :
    ((U + t) * r) / M + (t * r) / M ≤
    (U * r) / M + (2 * t * r) / M + carryBit0 ((U + 2 * t) * r) (U * r) (2 * t * r) M := by
  have hsub : (U + 2 * t) * r - 2 * t * r = U * r := by
    have : (U + 2 * t) * r = U * r + 2 * t * r := by ring
    omega
  have hsum : (U + 2 * t) * r + U * r = 2 * (U * r) + 2 * (t * r) := by ring
  have hUt : (U + t) * r = U * r + t * r := by ring
  have h2t : 2 * t * r = t * r + t * r := by ring
  unfold carryBit0
  rw [hsub, hsum, hUt]
  set X := U * r
  set Y := t * r
  have hX := Nat.div_add_mod X M
  have hY := Nat.div_add_mod Y M
  have hmX := Nat.mod_lt X hM
  have hmY := Nat.mod_lt Y hM
  have hXY := (div_add_le_choose_carry X Y M hM).2
  have hYY := (div_add_le_choose_carry Y Y M hM).2
  rw [h2t, hXY, hYY]
  by_cases h1 : M ≤ X % M + Y % M
  · rw [if_pos h1]
    by_cases h2 : M ≤ Y % M + Y % M
    · rw [if_pos h2]; split_ifs <;> omega
    · rw [if_neg h2]
      have hge2 : M * (X / M + X / M + (Y / M + Y / M + 0) + 2) ≤ 2 * X + 2 * Y := by
        have h1' : M * (X / M + X / M + (Y / M + Y / M + 0) + 2) =
            2 * (M * (X / M)) + 2 * (M * (Y / M)) + 2 * M := by ring
        linarith
      have hdiv : X / M + X / M + (Y / M + Y / M + 0) + 2 ≤ (2 * X + 2 * Y) / M :=
        (Nat.le_div_iff_mul_le hM).mpr (by rw [Nat.mul_comm]; exact hge2)
      rw [if_pos hdiv]; omega
  · rw [if_neg h1]
    by_cases h2 : M ≤ Y % M + Y % M
    · rw [if_pos h2]; split_ifs <;> omega
    · rw [if_neg h2]; split_ifs <;> omega

-- Special S112 floor inequality (S = 6, P = 6, Q = 3, scaled by r)!
private theorem floor_ineq_S112 (r M : ℕ) (hM : 0 < M) :
    (4 * r) / M + r / M ≤
    (3 * r) / M + (2 * r) / M + carryBit0 (6 * r) (6 * r) (3 * r) M := by
  unfold carryBit0
  have hsub : 6 * r - 3 * r = 3 * r := by omega
  have hsum : 6 * r + 6 * r = 12 * r := by omega
  rw [hsub, hsum]
  set q := r / M
  set rem := r % M
  have hr : r = M * q + rem := (Nat.div_add_mod r M).symm
  have hrem : rem < M := Nat.mod_lt r hM
  have hdiv_k : ∀ k : ℕ, (k * r) / M = k * q + (k * rem) / M := by
    intro k
    have : k * r = M * (k * q) + k * rem := by rw [hr]; ring
    rw [this, Nat.mul_add_div hM]
  rw [hdiv_k 4, hdiv_k 3, hdiv_k 2, hdiv_k 6, hdiv_k 12]
  set d4 := 4 * rem / M
  set d3 := 3 * rem / M
  set d2 := 2 * rem / M
  set d6 := 6 * rem / M
  set d12 := 12 * rem / M
  by_cases c1 : 4 * rem < M
  · have h4 : d4 = 0 := Nat.div_eq_of_lt c1
    split_ifs <;> linarith
  · by_cases c2 : 3 * rem < M
    · have h4 : d4 = 1 := by
        dsimp [d4]
        have : 4 * rem = M * 1 + (4 * rem - M) := by omega
        rw [this, Nat.mul_add_div hM, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have h3 : d3 = 0 := Nat.div_eq_of_lt c2
      have h6 : d6 ≤ 1 := Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hM).mpr (by omega))
      have h12 : 3 ≤ d12 := (Nat.le_div_iff_mul_le hM).mpr (by omega)
      have hcond : 3 * q + d3 + (6 * q + d6) + (3 * q + d3) + 2 ≤ 12 * q + d12 := by linarith
      rw [if_pos hcond]; linarith
    · by_cases c3 : 2 * rem < M
      · have h4 : d4 ≤ 1 := Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hM).mpr (by omega))
        have h3 : 1 ≤ d3 := (Nat.le_div_iff_mul_le hM).mpr (by omega)
        split_ifs <;> linarith
      · by_cases c4 : 4 * rem < 3 * M
        · have h4 : d4 ≤ 2 := Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hM).mpr (by omega))
          have h3 : 1 ≤ d3 := (Nat.le_div_iff_mul_le hM).mpr (by omega)
          have h2 : 1 ≤ d2 := (Nat.le_div_iff_mul_le hM).mpr (by omega)
          split_ifs <;> linarith
        · have h4 : d4 ≤ 3 := Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hM).mpr (by omega))
          have h3 : 2 ≤ d3 := (Nat.le_div_iff_mul_le hM).mpr (by omega)
          have h2 : 1 ≤ d2 := (Nat.le_div_iff_mul_le hM).mpr (by omega)
          split_ifs <;> linarith

-- Elementary binomial max-term lower bound (ZERO Stirling!)
private theorem choose_max_term_lower (a b : ℕ) :
    (a + b) ^ (a + b) ≤ (a + b + 1) * Nat.choose (a + b) a * a ^ a * b ^ b := by
  have hterm : ∀ j ≤ a + b, Nat.choose (a + b) j * a ^ j * b ^ (a + b - j) ≤
      Nat.choose (a + b) a * a ^ a * b ^ b := by
    -- Step upward for j <= a, downward for j >= a
    have hup : ∀ d, ∀ j, j + d = a →
        Nat.choose (a + b) j * a ^ j * b ^ (a + b - j) ≤ Nat.choose (a + b) a * a ^ a * b ^ b := by
      intro d
      induction d with
      | zero => intro j hj; subst hj; simp
      | succ d ih =>
        intro j hj
        have hstep : Nat.choose (a + b) j * a ^ j * b ^ (a + b - j) ≤
            Nat.choose (a + b) (j + 1) * a ^ (j + 1) * b ^ (a + b - (j + 1)) := by
          have hch : Nat.choose (a + b) j * (a + b - j) = Nat.choose (a + b) (j + 1) * (j + 1) := by
            have := Nat.choose_succ_right_eq (a + b) j
            linarith
          have hsub : a + b - j = (a + b - (j + 1)) + 1 := by omega
          have hcmp : (j + 1) * b ≤ a * (a + b - j) := by
            have h1 : j + 1 ≤ a := by omega
            have h2 : b ≤ a + b - j := by omega
            exact Nat.mul_le_mul h1 h2
          have hmul : Nat.choose (a + b) j * a ^ j * b ^ (a + b - (j + 1)) * ((j + 1) * b) ≤
              Nat.choose (a + b) j * a ^ j * b ^ (a + b - (j + 1)) * (a * (a + b - j)) :=
            Nat.mul_le_mul_left _ hcmp
          have hL : Nat.choose (a + b) j * a ^ j * b ^ (a + b - (j + 1)) * ((j + 1) * b) =
              (j + 1) * (Nat.choose (a + b) j * a ^ j * b ^ (a + b - j)) := by
            rw [hsub, Nat.pow_succ]; ring
          have hR : Nat.choose (a + b) j * a ^ j * b ^ (a + b - (j + 1)) * (a * (a + b - j)) =
              (j + 1) * (Nat.choose (a + b) (j + 1) * a ^ (j + 1) * b ^ (a + b - (j + 1))) := by
            rw [Nat.pow_succ a]
            calc Nat.choose (a + b) j * a ^ j * b ^ (a + b - (j + 1)) * (a * (a + b - j))
                = (Nat.choose (a + b) j * (a + b - j)) * (a ^ j * a * b ^ (a + b - (j + 1))) := by ring
              _ = (Nat.choose (a + b) (j + 1) * (j + 1)) * (a ^ j * a * b ^ (a + b - (j + 1))) := by rw [hch]
              _ = (j + 1) * (Nat.choose (a + b) (j + 1) * (a ^ j * a) * b ^ (a + b - (j + 1))) := by ring
          rw [hL, hR] at hmul
          exact Nat.le_of_mul_le_mul_left hmul (by omega)
        exact Nat.le_trans hstep (ih (j + 1) (by omega))
    have hdown : ∀ d, ∀ j, j = a + d → j ≤ a + b →
        Nat.choose (a + b) j * a ^ j * b ^ (a + b - j) ≤ Nat.choose (a + b) a * a ^ a * b ^ b := by
      intro d
      induction d with
      | zero => intro j hj _; subst hj; simp
      | succ d ih =>
        intro j hj hle
        have hstep : Nat.choose (a + b) (a + d + 1) * a ^ (a + d + 1) * b ^ (a + b - (a + d + 1)) ≤
            Nat.choose (a + b) (a + d) * a ^ (a + d) * b ^ (a + b - (a + d)) := by
          have hch : Nat.choose (a + b) (a + d) * (a + b - (a + d)) =
              Nat.choose (a + b) (a + d + 1) * (a + d + 1) := by
            have := Nat.choose_succ_right_eq (a + b) (a + d)
            linarith
          have hsub : a + b - (a + d) = (a + b - (a + d + 1)) + 1 := by omega
          have hcmp : a * (a + b - (a + d)) ≤ (a + d + 1) * b := by
            have h1 : a ≤ a + d + 1 := by omega
            have h2 : a + b - (a + d) ≤ b := by omega
            exact Nat.mul_le_mul h1 h2
          have hmul : Nat.choose (a + b) (a + d + 1) * a ^ (a + d) * b ^ (a + b - (a + d + 1)) * (a * (a + b - (a + d))) ≤
              Nat.choose (a + b) (a + d + 1) * a ^ (a + d) * b ^ (a + b - (a + d + 1)) * ((a + d + 1) * b) :=
            Nat.mul_le_mul_left _ hcmp
          have hL : Nat.choose (a + b) (a + d + 1) * a ^ (a + d) * b ^ (a + b - (a + d + 1)) * (a * (a + b - (a + d))) =
              (a + b - (a + d)) * (Nat.choose (a + b) (a + d + 1) * a ^ (a + d + 1) * b ^ (a + b - (a + d + 1))) := by
            rw [Nat.pow_succ a]; ring
          have hR : Nat.choose (a + b) (a + d + 1) * a ^ (a + d) * b ^ (a + b - (a + d + 1)) * ((a + d + 1) * b) =
              (a + b - (a + d)) * (Nat.choose (a + b) (a + d) * a ^ (a + d) * b ^ (a + b - (a + d))) := by
            have hpowb : b ^ (a + b - (a + d)) = b ^ (a + b - (a + d + 1)) * b := by
              rw [hsub, Nat.pow_succ]
            rw [hpowb]
            calc Nat.choose (a + b) (a + d + 1) * a ^ (a + d) * b ^ (a + b - (a + d + 1)) * ((a + d + 1) * b)
                = (Nat.choose (a + b) (a + d + 1) * (a + d + 1)) * (a ^ (a + d) * (b ^ (a + b - (a + d + 1)) * b)) := by ring
              _ = (Nat.choose (a + b) (a + d) * (a + b - (a + d))) * (a ^ (a + d) * (b ^ (a + b - (a + d + 1)) * b)) := by rw [← hch]
              _ = (a + b - (a + d)) * (Nat.choose (a + b) (a + d) * a ^ (a + d) * (b ^ (a + b - (a + d + 1)) * b)) := by ring
          rw [hL, hR] at hmul
          exact Nat.le_of_mul_le_mul_left hmul (by omega)
        rw [hj]
        exact Nat.le_trans hstep (ih (a + d) rfl (by omega))
    intro j hj
    by_cases hja : j ≤ a
    · exact hup (a - j) j (by omega)
    · exact hdown (j - a) j (by omega) hj
  rw [add_pow]
  calc ∑ j ∈ Finset.range (a + b + 1), a ^ j * b ^ (a + b - j) * Nat.choose (a + b) j
      ≤ ∑ _j ∈ Finset.range (a + b + 1), Nat.choose (a + b) a * a ^ a * b ^ b := by
        apply Finset.sum_le_sum
        intro j hj
        have hle := hterm j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        calc a ^ j * b ^ (a + b - j) * Nat.choose (a + b) j
            = Nat.choose (a + b) j * a ^ j * b ^ (a + b - j) := by ring
          _ ≤ Nat.choose (a + b) a * a ^ a * b ^ b := hle
    _ = (a + b + 1) * Nat.choose (a + b) a * a ^ a * b ^ b := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

private def D_odd (s p q : ℕ) : ℕ :=
  ((Finset.Icc 3 (s + p)).filter Nat.Prime).prod (fun l => l ^ carryCount l s p q)

private def D0_odd (s p q : ℕ) : ℕ :=
  ((Finset.Icc 3 (s + p)).filter Nat.Prime).prod (fun l => l ^ carryCount0 l s p q)

private theorem finset_prod_pos_nat {ι : Type*} (S : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ S, 0 < f i) : 0 < S.prod f := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact Nat.mul_pos (h a (Finset.mem_insert_self a t)) (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

private theorem finset_prod_odd_nat {ι : Type*} (S : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ S, f i % 2 = 1) : S.prod f % 2 = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Nat.mul_mod, h a (Finset.mem_insert_self a t),
        ih (fun x hx => h x (Finset.mem_insert_of_mem hx))]

private theorem finset_prod_dvd_of_coprime_nat {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (f : ι → ℕ) (n : ℕ)
    (hcop : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.Coprime (f i) (f j))
    (hdvd : ∀ i ∈ S, f i ∣ n) : S.prod f ∣ n := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : f a ∣ n := hdvd a (Finset.mem_insert_self a t)
    have h2 : t.prod f ∣ n := ih
      (fun i hi j hj hij => hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
      (fun i hi => hdvd i (Finset.mem_insert_of_mem hi))
    have hc : Nat.Coprime (f a) (t.prod f) := by
      have hcop_t : ∀ x ∈ t, Nat.Coprime (f a) (f x) := fun x hx =>
        hcop a (Finset.mem_insert_self a t) x (Finset.mem_insert_of_mem hx) (fun heq => ha (heq ▸ hx))
      clear h1 h2 ih hcop hdvd ha
      induction t using Finset.induction_on with
      | empty => simp
      | insert b u hb ihu =>
        rw [Finset.prod_insert hb]
        exact Nat.Coprime.mul_right (hcop_t b (Finset.mem_insert_self b u))
          (ihu (fun x hx => hcop_t x (Finset.mem_insert_of_mem hx)))
    exact hc.mul_dvd_of_dvd_of_dvd h1 h2

private theorem D_odd_pos (s p q : ℕ) : 0 < D_odd s p q := by
  unfold D_odd
  exact finset_prod_pos_nat _ _ (fun l hl => Nat.pow_pos (Finset.mem_filter.mp hl).2.pos)

private theorem D0_odd_pos (s p q : ℕ) : 0 < D0_odd s p q := by
  unfold D0_odd
  exact finset_prod_pos_nat _ _ (fun l hl => Nat.pow_pos (Finset.mem_filter.mp hl).2.pos)

private theorem D_odd_odd (s p q : ℕ) : D_odd s p q % 2 = 1 := by
  unfold D_odd
  apply finset_prod_odd_nat
  intro l hl
  have hmem := Finset.mem_filter.mp hl
  have hge3 : 3 ≤ l := (Finset.mem_Icc.mp hmem.1).1
  have hne2 : l ≠ 2 := by omega
  have hodd : l % 2 = 1 := by
    rcases hmem.2.eq_two_or_odd with rfl | ho
    · exact absurd rfl hne2
    · exact ho
  rw [Nat.pow_mod, hodd, one_pow]
  rfl

private theorem D_odd_dvd_P_coeff (s p q j : ℕ) (hq : q < s) (hj : j ≤ p) :
    D_odd s p q ∣ Nat.choose (s - q - 1 + j) j * Nat.choose (p + q - j) q := by
  unfold D_odd
  apply finset_prod_dvd_of_coprime_nat
  · intro l1 hl1 l2 hl2 hne
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (Finset.mem_filter.mp hl1).2 (Finset.mem_filter.mp hl2).2).mpr hne)
  · intro l hl
    exact (pade_kummer_prime_power_divisor_aux s p q l hq (Finset.mem_filter.mp hl).2).1 j hj

private theorem D_odd_dvd_Q_coeff (s p q k : ℕ) (hq : q < s) (hk : k ≤ q) :
    D_odd s p q ∣ Nat.choose (s + p) k * Nat.choose (p + q - k) p := by
  unfold D_odd
  apply finset_prod_dvd_of_coprime_nat
  · intro l1 hl1 l2 hl2 hne
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (Finset.mem_filter.mp hl1).2 (Finset.mem_filter.mp hl2).2).mpr hne)
  · intro l hl
    exact (pade_kummer_prime_power_divisor_aux s p q l hq (Finset.mem_filter.mp hl).2).2 k hk

private theorem D0_odd_dvd_D_odd (s p q : ℕ) : D0_odd s p q ∣ D_odd s p q := by
  unfold D0_odd D_odd
  apply Finset.prod_dvd_prod_of_dvd
  intro l _
  apply Nat.pow_dvd_pow l
  apply Finset.sum_le_sum
  intro m _
  unfold carryBit0 carryBit
  have hle : (s - q - 1) / l ^ (m + 1) ≤ (s - q) / l ^ (m + 1) := Nat.div_le_div_right (by omega)
  split_ifs <;> omega

private theorem div_succ_eq (p M : ℕ) (hM : 0 < M) :
    (p + 1) / M = p / M + if M ∣ (p + 1) then 1 else 0 := by
  have hp := Nat.div_add_mod p M
  have hmp := Nat.mod_lt p hM
  by_cases hd : M ∣ (p + 1)
  · rw [if_pos hd]
    obtain ⟨k, hk⟩ := hd
    have hk_eq : k = p / M + 1 := by
      have h1 : M * k = M * (p / M) + (p % M + 1) := by omega
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : M * k ≤ M * (p / M) := Nat.mul_le_mul_left M (by omega)
        omega
      · have : M * (p / M + 1) < M * k := Nat.mul_lt_mul_of_pos_left hgt hM
        rw [Nat.mul_add, Nat.mul_one] at this
        omega
    rw [hk, hk_eq, Nat.mul_div_cancel_left _ hM]
  · rw [if_neg hd]
    have hlt : p % M + 1 < M := by
      by_contra hge
      have heq : p % M + 1 = M := by omega
      apply hd
      refine ⟨p / M + 1, ?_⟩
      rw [Nat.mul_add, Nat.mul_one]; omega
    have heq : p + 1 = M * (p / M) + (p % M + 1) := by omega
    rw [heq, Nat.mul_add_div hM, Nat.div_eq_of_lt hlt, Nat.add_zero]

private theorem D0_odd_dvd_D_odd_mul_succ (s p q : ℕ) :
    D0_odd s p q ∣ D_odd s (p + 1) q * (p + 1) := by
  unfold D0_odd
  apply finset_prod_dvd_of_coprime_nat
  · intro l1 hl1 l2 hl2 hne
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (Finset.mem_filter.mp hl1).2 (Finset.mem_filter.mp hl2).2).mpr hne)
  · intro l hl
    have hmem := Finset.mem_filter.mp hl
    have hlP : Nat.Prime l := hmem.2
    have : Fact l.Prime := ⟨hlP⟩
    have hl_in : l ∈ (Finset.Icc 3 (s + (p + 1))).filter Nat.Prime := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      have h1 := Finset.mem_Icc.mp hmem.1
      exact ⟨⟨h1.1, by omega⟩, hlP⟩
    have hdvd_D : l ^ carryCount l s (p + 1) q ∣ D_odd s (p + 1) q :=
      Finset.dvd_prod_of_mem _ hl_in
    have hdvd_p1 : l ^ padicValNat l (p + 1) ∣ (p + 1) := pow_padicValNat_dvd
    have hsum_le : carryCount0 l s p q ≤ carryCount l s (p + 1) q + padicValNat l (p + 1) := by
      have hcc_sub : ∑ m ∈ Finset.range (s + p), carryBit s (p + 1) q (l ^ (m + 1)) ≤
          carryCount l s (p + 1) q := by
        unfold carryCount
        rw [show s + (p + 1) = (s + p) + 1 by omega, Finset.sum_range_succ]
        omega
      have hdv_count : ∑ m ∈ Finset.range (s + p), (if l ^ (m + 1) ∣ (p + 1) then 1 else 0) ≤
          padicValNat l (p + 1) := by
        rw [Finset.sum_boole, Nat.cast_id]
        have hsub : (Finset.range (s + p)).filter (fun m => l ^ (m + 1) ∣ (p + 1)) ⊆
            Finset.range (padicValNat l (p + 1)) := by
          intro m hm
          rw [Finset.mem_range]
          have hdvd := (Finset.mem_filter.mp hm).2
          have hle := (padicValNat_dvd_iff_le (by omega : p + 1 ≠ 0)).mp hdvd
          omega
        calc ((Finset.range (s + p)).filter (fun m => l ^ (m + 1) ∣ (p + 1))).card
            ≤ (Finset.range (padicValNat l (p + 1))).card := Finset.card_le_card hsub
          _ = padicValNat l (p + 1) := Finset.card_range _
      have hpt : carryCount0 l s p q ≤
          (∑ m ∈ Finset.range (s + p), carryBit s (p + 1) q (l ^ (m + 1))) +
          (∑ m ∈ Finset.range (s + p), if l ^ (m + 1) ∣ (p + 1) then 1 else 0) := by
        unfold carryCount0
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro m _
        set M := l ^ (m + 1)
        have hM : 0 < M := Nat.pow_pos hlP.pos
        have h1 : (s - q - 1) / M ≤ (s - q) / M := Nat.div_le_div_right (by omega)
        have h2 : (s + p) / M ≤ (s + (p + 1)) / M := Nat.div_le_div_right (by omega)
        have h3 := div_succ_eq p M hM
        unfold carryBit0 carryBit
        by_cases hdiv : M ∣ (p + 1)
        · rw [if_pos hdiv]; split_ifs <;> omega
        · rw [if_neg hdiv] at h3 ⊢; split_ifs <;> omega
      omega
    exact dvd_trans (Nat.pow_dvd_pow l hsum_le) (by rw [pow_add]; exact mul_dvd_mul hdvd_D hdvd_p1)

private theorem carryCount0_two_le (s p q : ℕ) (hsp : 1 ≤ s + p) :
    2 ^ carryCount0 2 s p q ≤ s + p := by
  have hle : carryCount0 2 s p q ≤ Nat.log 2 (s + p) := by
    unfold carryCount0
    have hsplit : ∑ m ∈ Finset.range (s + p), carryBit0 s p q (2 ^ (m + 1)) ≤
        ∑ m ∈ Finset.range (s + p), if m < Nat.log 2 (s + p) then 1 else 0 := by
      apply Finset.sum_le_sum
      intro m _
      by_cases hlt : m < Nat.log 2 (s + p)
      · rw [if_pos hlt]; unfold carryBit0; split_ifs <;> omega
      · rw [if_neg hlt]
        have hpow_gt : s + p < 2 ^ (m + 1) := by
          have h1 : s + p < 2 ^ (Nat.log 2 (s + p) + 1) := Nat.lt_pow_succ_log_self (by decide) (s + p)
          have h2 : 2 ^ (Nat.log 2 (s + p) + 1) ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hdiv0 : (s + p) / 2 ^ (m + 1) = 0 := Nat.div_eq_of_lt hpow_gt
        unfold carryBit0
        rw [hdiv0]
        simp
    have hcard : ∑ m ∈ Finset.range (s + p), (if m < Nat.log 2 (s + p) then 1 else 0) ≤ Nat.log 2 (s + p) := by
      rw [Finset.sum_boole, Nat.cast_id]
      have hsub : (Finset.range (s + p)).filter (fun m => m < Nat.log 2 (s + p)) ⊆
          Finset.range (Nat.log 2 (s + p)) := by
        intro m hm; exact Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
      calc ((Finset.range (s + p)).filter (fun m => m < Nat.log 2 (s + p))).card
          ≤ (Finset.range (Nat.log 2 (s + p))).card := Finset.card_le_card hsub
        _ = Nat.log 2 (s + p) := Finset.card_range _
    omega
  exact le_trans (Nat.pow_le_pow_right (by decide) hle) (Nat.pow_log_le_self 2 (by omega))

private theorem factorial_quot_dvd_D0 (s p q A1 A2 B1 B2 : ℕ)
    (hA1 : A1 ≤ s + p) (hA2 : A2 ≤ s + p) (hB1 : B1 ≤ s + p) (hB2 : B2 ≤ s + p)
    (hineq : ∀ M, 0 < M → A1 / M + A2 / M ≤ B1 / M + B2 / M + carryBit0 s p q M) :
    A1.factorial * A2.factorial ∣ 2 ^ carryCount0 2 s p q * D0_odd s p q * (B1.factorial * B2.factorial) := by
  have hLpos : A1.factorial * A2.factorial ≠ 0 :=
    mul_ne_zero (Nat.factorial_ne_zero A1) (Nat.factorial_ne_zero A2)
  have hRpos : 2 ^ carryCount0 2 s p q * D0_odd s p q * (B1.factorial * B2.factorial) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide)) (Nat.ne_of_gt (D0_odd_pos s p q)))
      (mul_ne_zero (Nat.factorial_ne_zero B1) (Nat.factorial_ne_zero B2))
  rw [← Nat.factorization_le_iff_dvd hLpos hRpos]
  intro l
  by_cases hl : Nat.Prime l
  · have : Fact l.Prime := ⟨hl⟩
    rw [Nat.factorization_def _ hl, Nat.factorization_def _ hl,
        padicValNat.mul (Nat.factorial_ne_zero A1) (Nat.factorial_ne_zero A2),
        padicValNat.mul (mul_ne_zero (pow_ne_zero _ (by decide)) (Nat.ne_of_gt (D0_odd_pos s p q)))
          (mul_ne_zero (Nat.factorial_ne_zero B1) (Nat.factorial_ne_zero B2)),
        padicValNat.mul (pow_ne_zero _ (by decide)) (Nat.ne_of_gt (D0_odd_pos s p q)),
        padicValNat.mul (Nat.factorial_ne_zero B1) (Nat.factorial_ne_zero B2)]
    rw [padicValNat_factorial_eq_sum_range l A1 (s + p) hA1,
        padicValNat_factorial_eq_sum_range l A2 (s + p) hA2,
        padicValNat_factorial_eq_sum_range l B1 (s + p) hB1,
        padicValNat_factorial_eq_sum_range l B2 (s + p) hB2]
    have hsum_le :
        (∑ m ∈ Finset.range (s + p), A1 / l ^ (m + 1)) + (∑ m ∈ Finset.range (s + p), A2 / l ^ (m + 1)) ≤
        (∑ m ∈ Finset.range (s + p), B1 / l ^ (m + 1)) + (∑ m ∈ Finset.range (s + p), B2 / l ^ (m + 1)) +
        carryCount0 l s p q := by
      unfold carryCount0
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro m _
      exact hineq (l ^ (m + 1)) (Nat.pow_pos hl.pos)
    by_cases hl2 : l = 2
    · subst hl2
      have h2v : padicValNat 2 (2 ^ carryCount0 2 s p q) = carryCount0 2 s p q :=
        padicValNat.prime_pow (carryCount0 2 s p q)
      omega
    · by_cases hbig : s + p < l
      · have hzero : ∀ n ≤ s + p, ∑ m ∈ Finset.range (s + p), n / l ^ (m + 1) = 0 := by
          intro n hn
          apply Finset.sum_eq_zero
          intro m _
          apply Nat.div_eq_of_lt
          calc n ≤ s + p := hn
            _ < l := hbig
            _ = l ^ 1 := (pow_one l).symm
            _ ≤ l ^ (m + 1) := Nat.pow_le_pow_right hl.pos (by omega)
        rw [hzero A1 hA1, hzero A2 hA2]; omega
      · have hl_in : l ∈ (Finset.Icc 3 (s + p)).filter Nat.Prime := by
          rw [Finset.mem_filter, Finset.mem_Icc]
          have := hl.two_le
          exact ⟨⟨by omega, by omega⟩, hl⟩
        have hdvd : l ^ carryCount0 l s p q ∣ D0_odd s p q := Finset.dvd_prod_of_mem _ hl_in
        have hle_D : carryCount0 l s p q ≤ padicValNat l (D0_odd s p q) :=
          (padicValNat_dvd_iff_le (Nat.ne_of_gt (D0_odd_pos s p q))).mp hdvd
        omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hl]

private theorem choose_two_mul_le_four_pow (n : ℕ) : Nat.choose (2 * n) n ≤ 4 ^ n := by
  have h1 : Nat.choose (2 * n) n ≤ ∑ j ∈ Finset.range (2 * n + 1), Nat.choose (2 * n) j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  rw [Nat.sum_range_choose, pow_mul] at h1
  exact h1

private theorem caseA_D0_lower (U t r : ℕ) (hU : 1 ≤ U) (_ht : 1 ≤ t) (hr : 1 ≤ r) :
    ((U + t) ^ (U + t) * t ^ t) ^ r ≤
    ((U + t) * r + 1) * ((2 * U + 2 * t) * r) * D0_odd ((U + 2 * t) * r) (U * r) (2 * t * r) *
      (U ^ U * (2 * t) ^ (2 * t)) ^ r := by
  set s := (U + 2 * t) * r
  set p := U * r
  set q := 2 * t * r
  have hsp_eq : s + p = (2 * U + 2 * t) * r := by dsimp [s, p]; ring
  have hsp_pos : 1 ≤ s + p := by rw [hsp_eq]; nlinarith
  have hdvd := factorial_quot_dvd_D0 s p q ((U + t) * r) (t * r) (U * r) (2 * t * r)
    (by rw [hsp_eq]; nlinarith) (by rw [hsp_eq]; nlinarith) (by rw [hsp_eq]; nlinarith) (by rw [hsp_eq]; nlinarith)
    (fun M hM => floor_ineq_caseA U t r M hM)
  have hfac_le : ((U + t) * r).factorial * (t * r).factorial ≤
      (s + p) * D0_odd s p q * ((U * r).factorial * (2 * t * r).factorial) := by
    have h1 := Nat.le_of_dvd (mul_pos (mul_pos (Nat.pow_pos (by decide)) (D0_odd_pos s p q))
      (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))) hdvd
    have h2 := carryCount0_two_le s p q hsp_pos
    calc ((U + t) * r).factorial * (t * r).factorial
        ≤ 2 ^ carryCount0 2 s p q * D0_odd s p q * ((U * r).factorial * (2 * t * r).factorial) := h1
      _ ≤ (s + p) * D0_odd s p q * ((U * r).factorial * (2 * t * r).factorial) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
  have hch1 := Nat.choose_mul_factorial_mul_factorial (show U * r ≤ (U + t) * r by nlinarith)
  rw [show (U + t) * r - U * r = t * r by rw [Nat.add_mul]; omega] at hch1
  have hch2 := Nat.choose_mul_factorial_mul_factorial (show t * r ≤ 2 * t * r by nlinarith)
  rw [show 2 * t * r - t * r = t * r by rw [show 2 * t * r = t * r + t * r by ring]; omega] at hch2
  have hch_le : Nat.choose ((U + t) * r) (U * r) ≤ (s + p) * D0_odd s p q * Nat.choose (2 * t * r) (t * r) := by
    have hmul : Nat.choose ((U + t) * r) (U * r) * ((U * r).factorial * (t * r).factorial * (t * r).factorial) ≤
        ((s + p) * D0_odd s p q * Nat.choose (2 * t * r) (t * r)) * ((U * r).factorial * (t * r).factorial * (t * r).factorial) := by
      calc Nat.choose ((U + t) * r) (U * r) * ((U * r).factorial * (t * r).factorial * (t * r).factorial)
          = (Nat.choose ((U + t) * r) (U * r) * (U * r).factorial * (t * r).factorial) * (t * r).factorial := by ring
        _ = ((U + t) * r).factorial * (t * r).factorial := by rw [hch1]
        _ ≤ (s + p) * D0_odd s p q * ((U * r).factorial * (2 * t * r).factorial) := hfac_le
        _ = (s + p) * D0_odd s p q * ((U * r).factorial * (Nat.choose (2 * t * r) (t * r) * (t * r).factorial * (t * r).factorial)) := by
            rw [← hch2]
        _ = ((s + p) * D0_odd s p q * Nat.choose (2 * t * r) (t * r)) * ((U * r).factorial * (t * r).factorial * (t * r).factorial) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  have h4 := choose_two_mul_le_four_pow (t * r)
  rw [show 2 * (t * r) = 2 * t * r by ring] at h4
  have hch_le4 : Nat.choose ((U + t) * r) (U * r) ≤ (s + p) * D0_odd s p q * 4 ^ (t * r) :=
    le_trans hch_le (Nat.mul_le_mul_left _ h4)
  have hmax := choose_max_term_lower (U * r) (t * r)
  rw [show U * r + t * r = (U + t) * r by ring] at hmax
  have hcomb : ((U + t) * r) ^ ((U + t) * r) ≤
      ((U + t) * r + 1) * (s + p) * D0_odd s p q * 4 ^ (t * r) * (U * r) ^ (U * r) * (t * r) ^ (t * r) := by
    calc ((U + t) * r) ^ ((U + t) * r)
        ≤ ((U + t) * r + 1) * Nat.choose ((U + t) * r) (U * r) * (U * r) ^ (U * r) * (t * r) ^ (t * r) := hmax
      _ ≤ ((U + t) * r + 1) * ((s + p) * D0_odd s p q * 4 ^ (t * r)) * (U * r) ^ (U * r) * (t * r) ^ (t * r) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hch_le4))
      _ = ((U + t) * r + 1) * (s + p) * D0_odd s p q * 4 ^ (t * r) * (U * r) ^ (U * r) * (t * r) ^ (t * r) := by ring
  -- Multiply by t ^ (t * r) and cancel r ^ ((U + t) * r)
  have hrpow_pos : 0 < r ^ ((U + t) * r) := Nat.pow_pos (by omega)
  have hscaled := Nat.mul_le_mul_right (t ^ (t * r)) hcomb
  have hL_eq : ((U + t) * r) ^ ((U + t) * r) * t ^ (t * r) =
      ((U + t) ^ (U + t) * t ^ t) ^ r * r ^ ((U + t) * r) := by
    rw [Nat.mul_pow (U + t) r, Nat.mul_pow ((U + t) ^ (U + t)) (t ^ t), ← Nat.pow_mul, ← Nat.pow_mul]
    ring
  have hR_eq : ((U + t) * r + 1) * (s + p) * D0_odd s p q * 4 ^ (t * r) * (U * r) ^ (U * r) * (t * r) ^ (t * r) * t ^ (t * r) =
      (((U + t) * r + 1) * ((2 * U + 2 * t) * r) * D0_odd s p q * (U ^ U * (2 * t) ^ (2 * t)) ^ r) * r ^ ((U + t) * r) := by
    rw [hsp_eq, Nat.mul_pow U r, Nat.mul_pow t r, Nat.mul_pow (U ^ U) ((2 * t) ^ (2 * t)),
        ← Nat.pow_mul U U r, ← Nat.pow_mul (2 * t) (2 * t) r]
    have h2t_pow : (2 * t) ^ (2 * t * r) = 4 ^ (t * r) * t ^ (t * r) * t ^ (t * r) := by
      calc (2 * t) ^ (2 * t * r) = ((2 * t) ^ 2) ^ (t * r) := by rw [← Nat.pow_mul]; congr 1; ring
        _ = (4 * t * t) ^ (t * r) := by congr 1; ring
        _ = 4 ^ (t * r) * t ^ (t * r) * t ^ (t * r) := by rw [Nat.mul_pow, Nat.mul_pow]
    have hr_add : r ^ (U * r) * r ^ (t * r) = r ^ ((U + t) * r) := by
      rw [← Nat.pow_add]; congr 1; ring
    rw [h2t_pow]
    calc ((U + t) * r + 1) * ((2 * U + 2 * t) * r) * D0_odd s p q * 4 ^ (t * r) *
          (U ^ (U * r) * r ^ (U * r)) * (t ^ (t * r) * r ^ (t * r)) * t ^ (t * r)
        = ((U + t) * r + 1) * ((2 * U + 2 * t) * r) * D0_odd s p q *
          (U ^ (U * r) * (4 ^ (t * r) * t ^ (t * r) * t ^ (t * r))) * (r ^ (U * r) * r ^ (t * r)) := by ring
      _ = (((U + t) * r + 1) * ((2 * U + 2 * t) * r) * D0_odd s p q *
          (U ^ (U * r) * (4 ^ (t * r) * t ^ (t * r) * t ^ (t * r)))) * r ^ ((U + t) * r) := by rw [hr_add]
  rw [hL_eq, hR_eq] at hscaled
  exact Nat.le_of_mul_le_mul_right hscaled hrpow_pos

private theorem S112_D0_lower (r : ℕ) (hr : 1 ≤ r) :
    64 ^ r ≤ (4 * r + 1) * (12 * r) * D0_odd (6 * r) (6 * r) (3 * r) * 27 ^ r := by
  have hsp_eq : 6 * r + 6 * r = 12 * r := by ring
  have hsp_pos : 1 ≤ 6 * r + 6 * r := by omega
  have hdvd := factorial_quot_dvd_D0 (6 * r) (6 * r) (3 * r) (4 * r) r (3 * r) (2 * r)
    (by omega) (by omega) (by omega) (by omega) (fun M hM => floor_ineq_S112 r M hM)
  have hfac_le : (4 * r).factorial * r.factorial ≤
      (12 * r) * D0_odd (6 * r) (6 * r) (3 * r) * ((3 * r).factorial * (2 * r).factorial) := by
    have h1 := Nat.le_of_dvd (mul_pos (mul_pos (Nat.pow_pos (by decide)) (D0_odd_pos _ _ _))
      (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))) hdvd
    have h2 := carryCount0_two_le (6 * r) (6 * r) (3 * r) hsp_pos
    rw [hsp_eq] at h2
    calc (4 * r).factorial * r.factorial
        ≤ 2 ^ carryCount0 2 (6 * r) (6 * r) (3 * r) * D0_odd (6 * r) (6 * r) (3 * r) *
          ((3 * r).factorial * (2 * r).factorial) := h1
      _ ≤ (12 * r) * D0_odd (6 * r) (6 * r) (3 * r) * ((3 * r).factorial * (2 * r).factorial) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
  have hch1 := Nat.choose_mul_factorial_mul_factorial (show 3 * r ≤ 4 * r by omega)
  rw [show 4 * r - 3 * r = r by omega] at hch1
  have hch2 := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * r by omega)
  rw [show 2 * r - r = r by omega] at hch2
  have hch_le : Nat.choose (4 * r) (3 * r) ≤ (12 * r) * D0_odd (6 * r) (6 * r) (3 * r) * Nat.choose (2 * r) r := by
    have hmul : Nat.choose (4 * r) (3 * r) * ((3 * r).factorial * r.factorial * r.factorial) ≤
        ((12 * r) * D0_odd (6 * r) (6 * r) (3 * r) * Nat.choose (2 * r) r) * ((3 * r).factorial * r.factorial * r.factorial) := by
      calc Nat.choose (4 * r) (3 * r) * ((3 * r).factorial * r.factorial * r.factorial)
          = (Nat.choose (4 * r) (3 * r) * (3 * r).factorial * r.factorial) * r.factorial := by ring
        _ = (4 * r).factorial * r.factorial := by rw [hch1]
        _ ≤ (12 * r) * D0_odd (6 * r) (6 * r) (3 * r) * ((3 * r).factorial * (2 * r).factorial) := hfac_le
        _ = (12 * r) * D0_odd (6 * r) (6 * r) (3 * r) * ((3 * r).factorial * (Nat.choose (2 * r) r * r.factorial * r.factorial)) := by
            rw [← hch2]
        _ = ((12 * r) * D0_odd (6 * r) (6 * r) (3 * r) * Nat.choose (2 * r) r) * ((3 * r).factorial * r.factorial * r.factorial) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  have hch_le4 : Nat.choose (4 * r) (3 * r) ≤ (12 * r) * D0_odd (6 * r) (6 * r) (3 * r) * 4 ^ r :=
    le_trans hch_le (Nat.mul_le_mul_left _ (choose_two_mul_le_four_pow r))
  have hmax := choose_max_term_lower (3 * r) r
  rw [show 3 * r + r = 4 * r by ring] at hmax
  have hcomb : (4 * r) ^ (4 * r) ≤
      (4 * r + 1) * (12 * r) * D0_odd (6 * r) (6 * r) (3 * r) * 4 ^ r * (3 * r) ^ (3 * r) * r ^ r := by
    calc (4 * r) ^ (4 * r)
        ≤ (4 * r + 1) * Nat.choose (4 * r) (3 * r) * (3 * r) ^ (3 * r) * r ^ r := hmax
      _ ≤ (4 * r + 1) * ((12 * r) * D0_odd (6 * r) (6 * r) (3 * r) * 4 ^ r) * (3 * r) ^ (3 * r) * r ^ r :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hch_le4))
      _ = (4 * r + 1) * (12 * r) * D0_odd (6 * r) (6 * r) (3 * r) * 4 ^ r * (3 * r) ^ (3 * r) * r ^ r := by ring
  have hL : (4 * r) ^ (4 * r) = 64 ^ r * (4 ^ r * r ^ (4 * r)) := by
    rw [Nat.mul_pow 4 r, show 4 ^ (4 * r) = 64 ^ r * 4 ^ r by
      rw [show (64 : ℕ) = 4 ^ 3 by decide, ← Nat.pow_mul, ← Nat.pow_add]; congr 1; ring]
    ring
  have hR : (4 * r + 1) * (12 * r) * D0_odd (6 * r) (6 * r) (3 * r) * 4 ^ r * (3 * r) ^ (3 * r) * r ^ r =
      ((4 * r + 1) * (12 * r) * D0_odd (6 * r) (6 * r) (3 * r) * 27 ^ r) * (4 ^ r * r ^ (4 * r)) := by
    rw [Nat.mul_pow 3 r, show 3 ^ (3 * r) = 27 ^ r by rw [show (27 : ℕ) = 3 ^ 3 by decide, ← Nat.pow_mul]]
    have hr4 : r ^ (3 * r) * r ^ r = r ^ (4 * r) := by rw [← Nat.pow_add]; congr 1; ring
    calc (4 * r + 1) * (12 * r) * D0_odd (6 * r) (6 * r) (3 * r) * 4 ^ r * (27 ^ r * r ^ (3 * r)) * r ^ r
        = ((4 * r + 1) * (12 * r) * D0_odd (6 * r) (6 * r) (3 * r) * 27 ^ r) * (4 ^ r * (r ^ (3 * r) * r ^ r)) := by ring
      _ = ((4 * r + 1) * (12 * r) * D0_odd (6 * r) (6 * r) (3 * r) * 27 ^ r) * (4 ^ r * r ^ (4 * r)) := by rw [hr4]
  rw [hL, hR] at hcomb
  exact Nat.le_of_mul_le_mul_right hcomb (mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega)))

/-- **Public Theorem 2 (Prime-Power Multiplicity Kummer-Carry Divisor Theorem for Pade Approximants)**:
For every `q < s`, `p`, and prime `l`, let `c` be the number of prime powers `l^(m+1)` (`m < s + p`)
satisfying `(s - q - 1) % l^(m+1) + p % l^(m+1) + q % l^(m+1) ≥ 2 * l^(m+1) - 1`.
Then `l ^ c` divides every polynomial coefficient of both Pade polynomials `P_{s,p,q}` and `Q_{s,p,q}`. -/
theorem pade_kummer_prime_power_divisor (s p q l : ℕ) (hq : q < s) (hl : Nat.Prime l) :
    let c := ((Finset.range (s + p)).filter (fun m =>
      2 * l ^ (m + 1) - 1 ≤ (s - q - 1) % l ^ (m + 1) + p % l ^ (m + 1) + q % l ^ (m + 1))).card
    (∀ j ≤ p, l ^ c ∣ Nat.choose (s - q - 1 + j) j * Nat.choose (p + q - j) q) ∧
    (∀ k ≤ q, l ^ c ∣ Nat.choose (s + p) k * Nat.choose (p + q - k) p) := by
  intro c
  have hc : c = carryCount l s p q := by
    dsimp [c, carryCount]
    have hsb : ∑ m ∈ Finset.range (s + p),
        (if 2 * l ^ (m + 1) - 1 ≤ (s - q - 1) % l ^ (m + 1) + p % l ^ (m + 1) + q % l ^ (m + 1) then 1 else 0) =
        ((Finset.range (s + p)).filter (fun m =>
          2 * l ^ (m + 1) - 1 ≤ (s - q - 1) % l ^ (m + 1) + p % l ^ (m + 1) + q % l ^ (m + 1))).card := by
      rw [Finset.sum_boole, Nat.cast_id]
    rw [← hsb]
    apply Finset.sum_congr rfl
    intro m _
    have hM : 0 < l ^ (m + 1) := Nat.pow_pos hl.pos
    have hiff := carryBit_iff_mod s p q (l ^ (m + 1)) hq hM
    unfold carryBit
    by_cases h1 : (s - q - 1) / l ^ (m + 1) + p / l ^ (m + 1) + q / l ^ (m + 1) + 2 ≤ (s + p) / l ^ (m + 1)
    · rw [if_pos h1, if_pos (hiff.mp h1)]
    · rw [if_neg h1, if_neg (fun h2 => h1 (hiff.mpr h2))]
  rw [hc]
  exact pade_kummer_prime_power_divisor_aux s p q l hq hl

/-- **Public Theorem 3 (Universal Elementary Binomial Kummer Odd-Divisor Theorem)**:
For every `U ≥ 1`, `t ≥ 1`, and `r ≥ 1`, setting `s = (U + 2*t)*r`, `p = U*r`, `q = 2*t*r`,
there exists an odd integer `D` dividing every coefficient of both `P_{s,p,q}` and `Q_{s,p,q}`
such that `((U + t)^(U + t) * t^t)^r ≤ ((U + t)*r + 1) * ((2*U + 2*t)*r) * D * (U^U * (2*t)^(2*t))^r`. -/
theorem pade_universal_binomial_kummer_divisor (U t r : ℕ) (hU : 1 ≤ U) (ht : 1 ≤ t) (hr : 1 ≤ r) :
    let s := (U + 2 * t) * r
    let p := U * r
    let q := 2 * t * r
    ∃ D : ℕ, D % 2 = 1 ∧
      (∀ j ≤ p, D ∣ Nat.choose (s - q - 1 + j) j * Nat.choose (p + q - j) q) ∧
      (∀ k ≤ q, D ∣ Nat.choose (s + p) k * Nat.choose (p + q - k) p) ∧
      ((U + t) ^ (U + t) * t ^ t) ^ r ≤
        ((U + t) * r + 1) * ((2 * U + 2 * t) * r) * D * (U ^ U * (2 * t) ^ (2 * t)) ^ r := by
  intro s p q
  have hq : q < s := by
    dsimp [s, q]
    have : (U + 2 * t) * r = U * r + 2 * t * r := by ring
    have hUr : 1 ≤ U * r := Nat.mul_pos hU hr
    omega
  refine ⟨D_odd s p q, D_odd_odd s p q,
    fun j hj => D_odd_dvd_P_coeff s p q j hq hj,
    fun k hk => D_odd_dvd_Q_coeff s p q k hq hk, ?_⟩
  have hdvd := D0_odd_dvd_D_odd s p q
  have hle : D0_odd s p q ≤ D_odd s p q := Nat.le_of_dvd (D_odd_pos s p q) hdvd
  have hlow := caseA_D0_lower U t r hU ht hr
  calc ((U + t) ^ (U + t) * t ^ t) ^ r
      ≤ ((U + t) * r + 1) * ((2 * U + 2 * t) * r) * D0_odd s p q * (U ^ U * (2 * t) ^ (2 * t)) ^ r := hlow
    _ ≤ ((U + t) * r + 1) * ((2 * U + 2 * t) * r) * D_odd s p q * (U ^ U * (2 * t) ^ (2 * t)) ^ r :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle)

private theorem D_odd_dvd_padeP (s p q : Nat) (z : Int) (hq : q < s) :
    ((D_odd s p q : Nat) : Int) ∣ padeP s p q z := by
  unfold padeP
  apply dvd_sumRange
  intro j hj
  rw [padeBinom_eq_choose, padeBinom_eq_choose]
  have hd : D_odd s p q ∣ Nat.choose (s - q - 1 + j) j * Nat.choose (p + q - j) q :=
    D_odd_dvd_P_coeff s p q j hq (by omega)
  exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd) _

private theorem D_odd_dvd_padeQ (s p q : Nat) (z : Int) (hq : q < s) :
    ((D_odd s p q : Nat) : Int) ∣ padeQ s p q z := by
  unfold padeQ
  apply dvd_sumRange
  intro k hk
  rw [padeBinom_eq_choose, padeBinom_eq_choose]
  have hd : D_odd s p q ∣ Nat.choose (s + p) k * Nat.choose (p + q - k) p :=
    D_odd_dvd_Q_coeff s p q k hq (by omega)
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hd) _) _

private theorem kummer_D_ex_none (S P Q : Nat) :
    ∀ r, 1 ≤ r → ∀ t ≤ 1, ∃ D : Nat, D % 2 = 1 ∧
      ((D : Int) ∣ padeP (S * r) (P * r + t) (Q * r) (-8)) ∧
      ((D : Int) ∣ padeQ (S * r) (P * r + t) (Q * r) (-8)) ∧
      1 ^ r ≤ 1 * r ^ 3 * D * 1 ^ r := by
  intro r hr t _
  refine ⟨1, rfl, one_dvd _, one_dvd _, ?_⟩
  simp only [Nat.one_pow, Nat.one_mul, Nat.mul_one]
  exact Nat.pow_pos (by omega)

private theorem kummer_D_ex_caseA (U t0 : Nat) (hU : 1 ≤ U) (ht0 : 1 ≤ t0) :
    let S := U + 2 * t0
    let P := U
    let Q := 2 * t0
    let K_num := (U + t0) ^ (U + t0) * t0 ^ t0
    let K_den := U ^ U * (2 * t0) ^ (2 * t0)
    let D_poly := 2 * (P + 1) * (S + P) * (P + t0 + 1)
    ∀ r, 1 ≤ r → ∀ t ≤ 1, ∃ D : Nat, D % 2 = 1 ∧
      ((D : Int) ∣ padeP (S * r) (P * r + t) (Q * r) (-8)) ∧
      ((D : Int) ∣ padeQ (S * r) (P * r + t) (Q * r) (-8)) ∧
      K_num ^ r ≤ D_poly * r ^ 3 * D * K_den ^ r := by
  intro S P Q K_num K_den D_poly r hr t ht
  have hq : Q * r < S * r := by
    dsimp [S, Q]
    have : (U + 2 * t0) * r = U * r + 2 * t0 * r := by ring
    have hUr : 1 ≤ U * r := Nat.mul_pos hU hr
    omega
  refine ⟨D_odd (S * r) (P * r + t) (Q * r), D_odd_odd _ _ _,
    D_odd_dvd_padeP _ _ _ (-8) hq, D_odd_dvd_padeQ _ _ _ (-8) hq, ?_⟩
  have hD0_le : D0_odd (S * r) (P * r) (Q * r) ≤ (P + 1) * r * D_odd (S * r) (P * r + t) (Q * r) := by
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · rw [Nat.add_zero]
      have h1 : D0_odd (S * r) (P * r) (Q * r) ≤ D_odd (S * r) (P * r) (Q * r) :=
        Nat.le_of_dvd (D_odd_pos _ _ _) (D0_odd_dvd_D_odd _ _ _)
      have hpr : 1 ≤ (P + 1) * r := Nat.mul_pos (by omega) hr
      calc D0_odd (S * r) (P * r) (Q * r)
          ≤ 1 * D_odd (S * r) (P * r) (Q * r) := by simpa using h1
        _ ≤ (P + 1) * r * D_odd (S * r) (P * r) (Q * r) := Nat.mul_le_mul_right _ hpr
    · have hdvd := D0_odd_dvd_D_odd_mul_succ (S * r) (P * r) (Q * r)
      have hpos : 0 < D_odd (S * r) (P * r + 1) (Q * r) * (P * r + 1) :=
        Nat.mul_pos (D_odd_pos _ _ _) (by omega)
      have h1 := Nat.le_of_dvd hpos hdvd
      have hpr : P * r + 1 ≤ (P + 1) * r := by
        have : (P + 1) * r = P * r + r := by ring
        omega
      calc D0_odd (S * r) (P * r) (Q * r)
          ≤ D_odd (S * r) (P * r + 1) (Q * r) * (P * r + 1) := h1
        _ = (P * r + 1) * D_odd (S * r) (P * r + 1) (Q * r) := Nat.mul_comm _ _
        _ ≤ (P + 1) * r * D_odd (S * r) (P * r + 1) (Q * r) := Nat.mul_le_mul_right _ hpr
  have hlow := caseA_D0_lower U t0 r hU ht0 hr
  have hUt_le : (U + t0) * r + 1 ≤ (P + t0 + 1) * r := by
    have : (P + t0 + 1) * r = (U + t0) * r + r := by dsimp [P]; ring
    omega
  have h2Ut : 2 * U + 2 * t0 = S + P := by dsimp [S, P]; omega
  rw [h2Ut] at hlow
  have h2U_eq : 2 * t0 * r = Q * r := rfl
  have hS_eq : (U + 2 * t0) * r = S * r := rfl
  have hP_eq : U * r = P * r := rfl
  rw [hS_eq, hP_eq, h2U_eq] at hlow
  calc K_num ^ r
      ≤ ((U + t0) * r + 1) * ((S + P) * r) * D0_odd (S * r) (P * r) (Q * r) * K_den ^ r := hlow
    _ ≤ ((P + t0 + 1) * r) * ((S + P) * r) * ((P + 1) * r * D_odd (S * r) (P * r + t) (Q * r)) * K_den ^ r :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ hUt_le) hD0_le)
    _ ≤ D_poly * r ^ 3 * D_odd (S * r) (P * r + t) (Q * r) * K_den ^ r := by
        have h1 : ((P + t0 + 1) * r) * ((S + P) * r) * ((P + 1) * r * D_odd (S * r) (P * r + t) (Q * r)) =
            ((P + 1) * (S + P) * (P + t0 + 1)) * r ^ 3 * D_odd (S * r) (P * r + t) (Q * r) := by ring
        have h2 : (P + 1) * (S + P) * (P + t0 + 1) ≤ D_poly := by
          dsimp [D_poly]
          have : 2 * (P + 1) * (S + P) * (P + t0 + 1) = 2 * ((P + 1) * (S + P) * (P + t0 + 1)) := by ring
          omega
        rw [h1]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2))

private theorem kummer_D_ex_S112 :
    ∀ r, 1 ≤ r → ∀ t ≤ 1, ∃ D : Nat, D % 2 = 1 ∧
      ((D : Int) ∣ padeP (6 * r) (6 * r + t) (3 * r) (-8)) ∧
      ((D : Int) ∣ padeQ (6 * r) (6 * r + t) (3 * r) (-8)) ∧
      64 ^ r ≤ (2 * (6 + 1) * (6 + 6) * 5) * r ^ 3 * D * 27 ^ r := by
  intro r hr t ht
  have hq : 3 * r < 6 * r := by omega
  refine ⟨D_odd (6 * r) (6 * r + t) (3 * r), D_odd_odd _ _ _,
    D_odd_dvd_padeP _ _ _ (-8) hq, D_odd_dvd_padeQ _ _ _ (-8) hq, ?_⟩
  have hD0_le : D0_odd (6 * r) (6 * r) (3 * r) ≤ 7 * r * D_odd (6 * r) (6 * r + t) (3 * r) := by
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · rw [Nat.add_zero]
      have h1 : D0_odd (6 * r) (6 * r) (3 * r) ≤ D_odd (6 * r) (6 * r) (3 * r) :=
        Nat.le_of_dvd (D_odd_pos _ _ _) (D0_odd_dvd_D_odd _ _ _)
      calc D0_odd (6 * r) (6 * r) (3 * r)
          ≤ 1 * D_odd (6 * r) (6 * r) (3 * r) := by simpa using h1
        _ ≤ 7 * r * D_odd (6 * r) (6 * r) (3 * r) := Nat.mul_le_mul_right _ (by omega)
    · have hdvd := D0_odd_dvd_D_odd_mul_succ (6 * r) (6 * r) (3 * r)
      have h1 := Nat.le_of_dvd (Nat.mul_pos (D_odd_pos _ _ _) (by omega)) hdvd
      calc D0_odd (6 * r) (6 * r) (3 * r)
          ≤ D_odd (6 * r) (6 * r + 1) (3 * r) * (6 * r + 1) := h1
        _ = (6 * r + 1) * D_odd (6 * r) (6 * r + 1) (3 * r) := Nat.mul_comm _ _
        _ ≤ 7 * r * D_odd (6 * r) (6 * r + 1) (3 * r) := Nat.mul_le_mul_right _ (by omega)
  have hlow := S112_D0_lower r hr
  have h4r : 4 * r + 1 ≤ 5 * r := by omega
  calc 64 ^ r
      ≤ (4 * r + 1) * (12 * r) * D0_odd (6 * r) (6 * r) (3 * r) * 27 ^ r := hlow
    _ ≤ (5 * r) * (12 * r) * (7 * r * D_odd (6 * r) (6 * r + t) (3 * r)) * 27 ^ r :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ h4r) hD0_le)
    _ ≤ (2 * (6 + 1) * (6 + 6) * 5) * r ^ 3 * D_odd (6 * r) (6 * r + t) (3 * r) * 27 ^ r := by
        have h1 : (5 * r) * (12 * r) * (7 * r * D_odd (6 * r) (6 * r + t) (3 * r)) =
            420 * r ^ 3 * D_odd (6 * r) (6 * r + t) (3 * r) := by ring
        rw [h1]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))


/- ### Section 8: Super-Diagonal 2-adic Kummer-Beta Engine, 6-Weight Karp Lyapunov Potential, and Breaking `22 / 15` -/

private theorem bound_Q_universal (s p q w : Nat) (hq : q < s) :
    (padeQ s p q (-8)).natAbs * (w ^ p * (w + 1) ^ (s - q)) ≤
    (q + 1) * (w + 9) ^ (s + p) := by
  unfold padeQ
  have hterm : ∀ k, k < q + 1 →
      (((-1 : Int) ^ k * ((padeBinom (s + p) k * padeBinom (p + q - k) p : Nat) : Int) * (-8 : Int) ^ k).natAbs) *
        (w ^ p * (w + 1) ^ (s - q)) ≤
      (w + 9) ^ (s + p) := by
    intro k hk
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast]
    have h1 : ((-1 : Int).natAbs) = 1 := rfl
    have h8 : ((-8 : Int).natAbs) = 8 := rfl
    rw [h1, h8, Nat.one_pow, Nat.one_mul]
    have hb1 : padeBinom (s + p) k * 8 ^ k * (w + 1) ^ (s + p - k) ≤ (w + 9) ^ (s + p) := by
      have h := padeBinom_term_le (s + p) k 8 (w + 1) (by omega)
      have hadd : 8 + (w + 1) = w + 9 := by omega
      rw [hadd] at h; exact h
    have hb2 : padeBinom (p + q - k) p * w ^ p ≤ (w + 1) ^ (p + q - k) := by
      have h := padeBinom_term_le (p + q - k) p w 1 (by omega)
      rw [Nat.one_pow, Nat.mul_one] at h; exact h
    have hmul :
        padeBinom (s + p) k * 8 ^ k * (w + 1) ^ (s - q) * (padeBinom (p + q - k) p * w ^ p) ≤
        padeBinom (s + p) k * 8 ^ k * (w + 1) ^ (s - q) * (w + 1) ^ (p + q - k) :=
      Nat.mul_le_mul_left _ hb2
    have hL :
        padeBinom (s + p) k * 8 ^ k * (w + 1) ^ (s - q) * (padeBinom (p + q - k) p * w ^ p) =
        padeBinom (s + p) k * padeBinom (p + q - k) p * 8 ^ k * (w ^ p * (w + 1) ^ (s - q)) := by ac_rfl
    have hR :
        padeBinom (s + p) k * 8 ^ k * (w + 1) ^ (s - q) * (w + 1) ^ (p + q - k) =
        padeBinom (s + p) k * 8 ^ k * (w + 1) ^ (s + p - k) := by
      rw [Nat.mul_assoc, ← Nat.pow_add, show (s - q) + (p + q - k) = s + p - k by omega]
    rw [hL, hR] at hmul
    exact Nat.le_trans hmul hb1
  have hsum := sumRange_natAbs_le (q + 1)
    (fun k => (-1 : Int) ^ k * ((padeBinom (s + p) k * padeBinom (p + q - k) p : Nat) : Int) * (-8 : Int) ^ k *
      ((w ^ p * (w + 1) ^ (s - q) : Nat) : Int))
    ((w + 9) ^ (s + p))
    (fun k hk => by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact hterm k hk)
  rw [sumRange_mul_right, Int.natAbs_mul, Int.natAbs_natCast] at hsum
  exact hsum



private theorem coprime_pow2_of_odd (M D : Nat) (hodd : D % 2 = 1) : Nat.Coprime (2 ^ M) D := by
  have h2 : Nat.Coprime 2 D := by
    rw [Nat.coprime_two_left]
    exact Nat.odd_iff.mpr hodd
  exact h2.pow_left M

private theorem pade_2adic_kummer_split
    (S P Q r δ u d2 u2 uP wP wQ K_num K_den D_poly : Nat)
    (hQ : Q < S) (hr : 1 ≤ r) (hδ : δ < 2 * S)
    (huP : 1 ≤ uP) (hwP : 1 ≤ wP) (hwQ : 1 ≤ wQ)
    (_hDp : 1 ≤ D_poly)
    (hc0 : 5 * (uP + 8 * wP) * (2 ^ (S + P) * uP ^ (S - Q) * (uP + 9 * wP) ^ Q * wP ^ P) ≤
           uP * (10 ^ (S - Q) * (uP + 8 * wP) ^ (S + P)))
    (hD_ex : ∀ t ≤ 1, ∃ D : Nat, D % 2 = 1 ∧
      ((D : Int) ∣ padeP (S * r) (P * r + t) (Q * r) (-8)) ∧
      ((D : Int) ∣ padeQ (S * r) (P * r + t) (Q * r) (-8)) ∧
      K_num ^ r ≤ D_poly * r ^ 3 * D * K_den ^ r)
    (heq : 2 ^ d2 * u2 = 3 ^ (2 * S * r + δ) * u + 1) :
    let M := min d2 (3 * (P + Q) * r + 3)
    let PP_num := (uP + 8 * wP) ^ (S + P) * K_den
    let PP_den := uP ^ (S - Q) * (uP + 9 * wP) ^ Q * wP ^ P * K_num
    let QQ_num := (wQ + 9) ^ (S + P) * K_den
    let QQ_den := wQ ^ P * (wQ + 1) ^ (S - Q) * K_num
    let KP := 2 * uP * (S + P + 1) * D_poly
    let KQ := 2 * (Q + 1) * (wQ + 9) * 3 ^ (2 * S) * D_poly
    (2 ^ M * PP_den ^ r ≤ KP * r ^ 4 * PP_num ^ r) ∨
    (2 ^ M * QQ_den ^ r ≤ KQ * r ^ 4 * u * QQ_num ^ r) := by
  intro M PP_num PP_den QQ_num QQ_den KP KQ
  have hq : Q * r < S * r := Nat.mul_lt_mul_of_pos_right hQ (by omega)
  have hnz := pade_linear_form_nonzero (S * r) (P * r) (Q * r) hq (-8)
    (1 : Int) ((3 ^ δ * u : Nat) : Int) (by decide) (by omega)
  have hex : ∃ t ≤ 1, 1 * padeP (S * r) (P * r + t) (Q * r) (-8) +
      ((3 ^ δ * u : Nat) : Int) * padeQ (S * r) (P * r + t) (Q * r) (-8) ≠ 0 := by
    rcases hnz with h0 | h1
    · exact ⟨0, by omega, h0⟩
    · exact ⟨1, by omega, h1⟩
  obtain ⟨t, ht, hne⟩ := hex
  obtain ⟨D, hD_odd, hD_P, hD_Q, hD_lb⟩ := hD_ex t ht
  have hdiv_pade := catalan_2adic_divisibility (S * r) (P * r + t) (Q * r) hq
  have hM_le_pade : M ≤ 3 * ((P * r + t) + Q * r + 1) := by
    have : M ≤ 3 * (P + Q) * r + 3 := Nat.min_le_right _ _
    have hmul : 3 * (P + Q) * r = 3 * (P * r + Q * r) := by ring
    omega
  have hM_le_d2 : M ≤ d2 := Nat.min_le_left _ _
  have hpow_le : ∀ (a b : Nat), a ≤ b → ((2 : Int) ^ a) ∣ ((2 : Int) ^ b) := by
    intro a b hab
    refine ⟨(2 : Int) ^ (b - a), ?_⟩
    rw [← Int.pow_add, show a + (b - a) = b by omega]
  have hdiv1 : ((2 : Int) ^ M) ∣ (padeP (S * r) (P * r + t) (Q * r) (-8) * (9 : Int) ^ (S * r) -
      padeQ (S * r) (P * r + t) (Q * r) (-8)) :=
    Int.dvd_trans (hpow_le M _ hM_le_pade) hdiv_pade
  have hheqZ : ((2 : Int) ^ d2) * (u2 : Int) = (3 : Int) ^ (2 * S * r + δ) * (u : Int) + 1 := by
    exact_mod_cast heq
  have hpow3 : (3 : Int) ^ (2 * S * r + δ) = (9 : Int) ^ (S * r) * (3 : Int) ^ δ := by
    rw [Int.pow_add, show 2 * S * r = 2 * (S * r) by ac_rfl, Int.pow_mul]
    rfl
  rw [hpow3] at hheqZ
  have hdiv2 : ((2 : Int) ^ M) ∣ ((9 : Int) ^ (S * r) * ((3 ^ δ * u : Nat) : Int) + 1) := by
    have h2d : ((2 : Int) ^ d2) ∣ ((9 : Int) ^ (S * r) * ((3 ^ δ * u : Nat) : Int) + 1) := by
      refine ⟨(u2 : Int), ?_⟩
      have hcast : ((3 ^ δ * u : Nat) : Int) = (3 : Int) ^ δ * (u : Int) := by push_cast; rfl
      rw [hcast]
      linear_combination -hheqZ
    exact Int.dvd_trans (hpow_le M d2 hM_le_d2) h2d
  set Pv := padeP (S * r) (P * r + t) (Q * r) (-8)
  set Qv := padeQ (S * r) (P * r + t) (Q * r) (-8)
  set c := ((3 ^ δ * u : Nat) : Int)
  have hdivL : ((2 : Int) ^ M) ∣ (1 * Pv + c * Qv) := by
    have hlin : 1 * Pv + c * Qv = Pv * ((9 : Int) ^ (S * r) * c + 1) - c * (Pv * (9 : Int) ^ (S * r) - Qv) := by
      ring
    rw [hlin]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_right hdiv2) (Int.dvd_mul_of_dvd_right hdiv1)
  have hD_divL : ((D : Int)) ∣ (1 * Pv + c * Qv) :=
    Int.dvd_add (Int.dvd_mul_of_dvd_right hD_P) (Int.dvd_mul_of_dvd_right hD_Q)
  have hnat_div2 : (2 ^ M) ∣ (1 * Pv + c * Qv).natAbs := by
    obtain ⟨k, hk⟩ := hdivL
    refine ⟨k.natAbs, ?_⟩
    rw [hk, Int.natAbs_mul, Int.natAbs_pow]; rfl
  have hnat_divD : D ∣ (1 * Pv + c * Qv).natAbs := by
    obtain ⟨k, hk⟩ := hD_divL
    refine ⟨k.natAbs, ?_⟩
    rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
  have hnat_div : (2 ^ M * D) ∣ (1 * Pv + c * Qv).natAbs :=
    (coprime_pow2_of_odd M D hD_odd).mul_dvd_of_dvd_of_dvd hnat_div2 hnat_divD
  have hpos : 0 < (1 * Pv + c * Qv).natAbs := Int.natAbs_pos.mpr hne
  have h2MD_le : 2 ^ M * D ≤ (1 * Pv + c * Qv).natAbs := Nat.le_of_dvd hpos hnat_div
  have htri : (1 * Pv + c * Qv).natAbs ≤ Pv.natAbs + (3 ^ δ * u) * Qv.natAbs := by
    calc (1 * Pv + c * Qv).natAbs ≤ (1 * Pv).natAbs + (c * Qv).natAbs := Int.natAbs_add_le _ _
      _ = Pv.natAbs + (3 ^ δ * u) * Qv.natAbs := by
        rw [Int.one_mul, Int.natAbs_mul, Int.natAbs_natCast]
  have h3d : 3 ^ δ ≤ 3 ^ (2 * S) := Nat.pow_le_pow_right (by decide) (by omega)
  have hsum_le : 2 ^ M * D ≤ Pv.natAbs + 3 ^ (2 * S) * u * Qv.natAbs := by
    have hmul : (3 ^ δ * u) * Qv.natAbs ≤ 3 ^ (2 * S) * u * Qv.natAbs :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3d)
    omega
  by_cases hbr : 2 ^ M * D ≤ 2 * Pv.natAbs
  · left
    -- Prove hdom for (S*r, P*r + t, Q*r) from hc0
    set A0 := 2 ^ (S + P) * uP ^ (S - Q) * (uP + 9 * wP) ^ Q * wP ^ P
    set B0 := 10 ^ (S - Q) * (uP + 8 * wP) ^ (S + P)
    have hA0_le_B0 : A0 ≤ B0 := by
      have hu1 : uP ≤ 5 * (uP + 8 * wP) := by omega
      have hmul : uP * A0 ≤ uP * B0 :=
        Nat.le_trans (Nat.mul_le_mul_right A0 hu1) hc0
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    have hA0r : A0 ^ r = 2 ^ (S * r + P * r) * uP ^ (S * r - Q * r) * (uP + 9 * wP) ^ (Q * r) * wP ^ (P * r) := by
      dsimp [A0]
      rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
          Nat.add_mul, Nat.mul_sub_right_distrib]
    have hB0r : B0 ^ r = 10 ^ (S * r - Q * r) * (uP + 8 * wP) ^ (S * r + P * r) := by
      dsimp [B0]
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_sub_right_distrib, Nat.add_mul]
    have hstep_AB : 5 * (uP + 8 * wP) * A0 ^ r ≤ uP * B0 ^ r := by
      have hr1 : r = 1 + (r - 1) := by omega
      rw [hr1, Nat.pow_add, Nat.pow_add, Nat.pow_one, Nat.pow_one]
      calc 5 * (uP + 8 * wP) * (A0 * A0 ^ (r - 1))
          = (5 * (uP + 8 * wP) * A0) * A0 ^ (r - 1) := by ac_rfl
        _ ≤ (uP * B0) * B0 ^ (r - 1) := Nat.mul_le_mul hc0 (Nat.pow_le_pow_left hA0_le_B0 _)
        _ = uP * (B0 * B0 ^ (r - 1)) := by ac_rfl
    have hdom : 2 ^ (S * r + (P * r + t) - 1) *
        (uP ^ (S * r - Q * r - 1) * (uP + 9 * wP) ^ (Q * r) * wP ^ (P * r + t)) ≤
        10 ^ (S * r - Q * r - 1) * (uP + 8 * wP) ^ (S * r + (P * r + t) - 1) := by
      have hsq_pos : 1 ≤ S * r - Q * r := by omega
      have hsp_pos : 1 ≤ S * r + P * r := by omega
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
      · rw [Nat.add_zero]
        have hmul_c : 0 < 2 * 10 * uP * (uP + 8 * wP) := by positivity
        apply Nat.le_of_mul_le_mul_left _ hmul_c
        have hL : (2 * 10 * uP * (uP + 8 * wP)) *
            (2 ^ (S * r + P * r - 1) * (uP ^ (S * r - Q * r - 1) * (uP + 9 * wP) ^ (Q * r) * wP ^ (P * r))) =
            10 * (uP + 8 * wP) * A0 ^ r := by
          rw [hA0r]
          have hp2 : 2 * 2 ^ (S * r + P * r - 1) = 2 ^ (S * r + P * r) := by
            rw [Nat.mul_comm, ← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hsp_pos]
          have hpu : uP * uP ^ (S * r - Q * r - 1) = uP ^ (S * r - Q * r) := by
            rw [Nat.mul_comm, ← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hsq_pos]
          calc (2 * 10 * uP * (uP + 8 * wP)) *
                (2 ^ (S * r + P * r - 1) * (uP ^ (S * r - Q * r - 1) * (uP + 9 * wP) ^ (Q * r) * wP ^ (P * r)))
              = 10 * (uP + 8 * wP) * ((2 * 2 ^ (S * r + P * r - 1)) * (uP * uP ^ (S * r - Q * r - 1)) *
                (uP + 9 * wP) ^ (Q * r) * wP ^ (P * r)) := by ring
            _ = 10 * (uP + 8 * wP) * (2 ^ (S * r + P * r) * uP ^ (S * r - Q * r) *
                (uP + 9 * wP) ^ (Q * r) * wP ^ (P * r)) := by rw [hp2, hpu]
        have hR : (2 * 10 * uP * (uP + 8 * wP)) *
            (10 ^ (S * r - Q * r - 1) * (uP + 8 * wP) ^ (S * r + P * r - 1)) =
            2 * uP * B0 ^ r := by
          rw [hB0r]
          have hp10 : 10 * 10 ^ (S * r - Q * r - 1) = 10 ^ (S * r - Q * r) := by
            rw [Nat.mul_comm, ← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hsq_pos]
          have hpuw : (uP + 8 * wP) * (uP + 8 * wP) ^ (S * r + P * r - 1) = (uP + 8 * wP) ^ (S * r + P * r) := by
            rw [Nat.mul_comm, ← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hsp_pos]
          calc (2 * 10 * uP * (uP + 8 * wP)) * (10 ^ (S * r - Q * r - 1) * (uP + 8 * wP) ^ (S * r + P * r - 1))
              = 2 * uP * ((10 * 10 ^ (S * r - Q * r - 1)) * ((uP + 8 * wP) * (uP + 8 * wP) ^ (S * r + P * r - 1))) := by ring
            _ = 2 * uP * (10 ^ (S * r - Q * r) * (uP + 8 * wP) ^ (S * r + P * r)) := by rw [hp10, hpuw]
        rw [hL, hR]
        calc 10 * (uP + 8 * wP) * A0 ^ r = 2 * (5 * (uP + 8 * wP) * A0 ^ r) := by ring
          _ ≤ 2 * (uP * B0 ^ r) := Nat.mul_le_mul_left 2 hstep_AB
          _ = 2 * uP * B0 ^ r := by ring
      · have hsub1 : S * r + (P * r + 1) - 1 = S * r + P * r := by omega
        rw [hsub1]
        have hmul_c : 0 < 10 * uP := by positivity
        apply Nat.le_of_mul_le_mul_left _ hmul_c
        have hL : (10 * uP) * (2 ^ (S * r + P * r) * (uP ^ (S * r - Q * r - 1) * (uP + 9 * wP) ^ (Q * r) * wP ^ (P * r + 1))) =
            10 * wP * A0 ^ r := by
          rw [hA0r, Nat.pow_succ wP]
          have hpu : uP * uP ^ (S * r - Q * r - 1) = uP ^ (S * r - Q * r) := by
            rw [Nat.mul_comm, ← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hsq_pos]
          calc (10 * uP) * (2 ^ (S * r + P * r) * (uP ^ (S * r - Q * r - 1) * (uP + 9 * wP) ^ (Q * r) * (wP ^ (P * r) * wP)))
              = 10 * wP * (2 ^ (S * r + P * r) * (uP * uP ^ (S * r - Q * r - 1)) * (uP + 9 * wP) ^ (Q * r) * wP ^ (P * r)) := by ring
            _ = 10 * wP * (2 ^ (S * r + P * r) * uP ^ (S * r - Q * r) * (uP + 9 * wP) ^ (Q * r) * wP ^ (P * r)) := by rw [hpu]
        have hR : (10 * uP) * (10 ^ (S * r - Q * r - 1) * (uP + 8 * wP) ^ (S * r + P * r)) = uP * B0 ^ r := by
          rw [hB0r]
          have hp10 : 10 * 10 ^ (S * r - Q * r - 1) = 10 ^ (S * r - Q * r) := by
            rw [Nat.mul_comm, ← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hsq_pos]
          calc (10 * uP) * (10 ^ (S * r - Q * r - 1) * (uP + 8 * wP) ^ (S * r + P * r))
              = uP * ((10 * 10 ^ (S * r - Q * r - 1)) * (uP + 8 * wP) ^ (S * r + P * r)) := by ring
            _ = uP * (10 ^ (S * r - Q * r) * (uP + 8 * wP) ^ (S * r + P * r)) := by rw [hp10]
        rw [hL, hR]
        have h10w : 10 * wP ≤ 5 * (uP + 8 * wP) := by omega
        exact Nat.le_trans (Nat.mul_le_mul_right (A0 ^ r) h10w) hstep_AB
    have hPbeta := pade_beta_integral_trinomial_bound (S * r) (P * r + t) (Q * r) uP wP hq huP hwP hdom
    rw [← padeP_eq_list_sum] at hPbeta
    -- Clean exponent form for Pv.natAbs
    set Pden0 := uP ^ (S - Q) * (uP + 9 * wP) ^ Q * wP ^ P
    set Pnum0 := (uP + 8 * wP) ^ (S + P)
    have hPden0_pow : Pden0 ^ r = uP ^ (S * r - Q * r) * (uP + 9 * wP) ^ (Q * r) * wP ^ (P * r) := by
      dsimp [Pden0]
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_sub_right_distrib]
    have hPnum0_pow : Pnum0 ^ r = (uP + 8 * wP) ^ (S * r + P * r) := by
      dsimp [Pnum0]
      rw [← Nat.pow_mul, Nat.add_mul]
    have hP_clean : Pv.natAbs * Pden0 ^ r ≤ uP * (S + P + 1) * r * Pnum0 ^ r := by
      have hsq_pos : 1 ≤ S * r - Q * r := by omega
      have hpu : uP * uP ^ (S * r - Q * r - 1) = uP ^ (S * r - Q * r) := by
        rw [Nat.mul_comm, ← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hsq_pos]
      have hwpt : wP ^ (P * r) ≤ wP ^ (P * r + t) := Nat.pow_le_pow_right hwP (by omega)
      have hlin : S * r + (P * r + t) ≤ (S + P + 1) * r := by
        have : (S + P + 1) * r = S * r + P * r + r := by ring
        omega
      have hpow_le_r : (uP + 8 * wP) ^ (S * r + (P * r + t) - 1) ≤ (uP + 8 * wP) ^ (S * r + P * r) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hm := Nat.mul_le_mul_left uP hPbeta
      calc Pv.natAbs * Pden0 ^ r
          = Pv.natAbs * (uP * uP ^ (S * r - Q * r - 1) * (uP + 9 * wP) ^ (Q * r) * wP ^ (P * r)) := by
              rw [hPden0_pow, hpu]
        _ ≤ Pv.natAbs * (uP * uP ^ (S * r - Q * r - 1) * (uP + 9 * wP) ^ (Q * r) * wP ^ (P * r + t)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hwpt)
        _ = uP * (Pv.natAbs * (uP ^ (S * r - Q * r - 1) * (uP + 9 * wP) ^ (Q * r) * wP ^ (P * r + t))) := by ring
        _ ≤ uP * ((S * r + (P * r + t)) * (uP + 8 * wP) ^ (S * r + (P * r + t) - 1)) := hm
        _ ≤ uP * (((S + P + 1) * r) * (uP + 8 * wP) ^ (S * r + P * r)) :=
              Nat.mul_le_mul_left uP (Nat.mul_le_mul hlin hpow_le_r)
        _ = uP * (S + P + 1) * r * Pnum0 ^ r := by rw [hPnum0_pow]; ring
    have hPPden_eq : PP_den ^ r = Pden0 ^ r * K_num ^ r := by
      dsimp [PP_den, Pden0]; rw [Nat.mul_pow]
    have hPPnum_eq : PP_num ^ r = Pnum0 ^ r * K_den ^ r := by
      dsimp [PP_num, Pnum0]; rw [Nat.mul_pow]
    rw [hPPden_eq, hPPnum_eq]
    calc 2 ^ M * (Pden0 ^ r * K_num ^ r)
        ≤ 2 ^ M * (Pden0 ^ r * (D_poly * r ^ 3 * D * K_den ^ r)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hD_lb)
      _ = (2 ^ M * D) * (Pden0 ^ r * D_poly * r ^ 3 * K_den ^ r) := by ring
      _ ≤ (2 * Pv.natAbs) * (Pden0 ^ r * D_poly * r ^ 3 * K_den ^ r) := Nat.mul_le_mul_right _ hbr
      _ = 2 * D_poly * r ^ 3 * (Pv.natAbs * Pden0 ^ r) * K_den ^ r := by ring
      _ ≤ 2 * D_poly * r ^ 3 * (uP * (S + P + 1) * r * Pnum0 ^ r) * K_den ^ r :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hP_clean)
      _ = KP * r ^ 4 * (Pnum0 ^ r * K_den ^ r) := by dsimp [KP]; ring
  · right
    have hbr2 : 2 ^ M * D ≤ 2 * 3 ^ (2 * S) * u * Qv.natAbs := by
      have : 2 ^ M * D ≤ 2 * (3 ^ (2 * S) * u * Qv.natAbs) := by omega
      simpa [Nat.mul_assoc] using this
    have hQbd := bound_Q_universal (S * r) (P * r + t) (Q * r) wQ hq
    set Qden0 := wQ ^ P * (wQ + 1) ^ (S - Q)
    set Qnum0 := (wQ + 9) ^ (S + P)
    have hQden0_pow : Qden0 ^ r = wQ ^ (P * r) * (wQ + 1) ^ (S * r - Q * r) := by
      dsimp [Qden0]
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_sub_right_distrib]
    have hQnum0_pow : Qnum0 ^ r = (wQ + 9) ^ (S * r + P * r) := by
      dsimp [Qnum0]
      rw [← Nat.pow_mul, Nat.add_mul]
    have hQ_clean : Qv.natAbs * Qden0 ^ r ≤ (Q + 1) * (wQ + 9) * r * Qnum0 ^ r := by
      have hden_le : Qden0 ^ r ≤ wQ ^ (P * r + t) * (wQ + 1) ^ (S * r - Q * r) := by
        rw [hQden0_pow]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hwQ (by omega))
      have hnum_le : (wQ + 9) ^ (S * r + (P * r + t)) ≤ (wQ + 9) * Qnum0 ^ r := by
        rw [hQnum0_pow, show (wQ + 9) * (wQ + 9) ^ (S * r + P * r) = (wQ + 9) ^ (S * r + P * r + 1) by
          rw [Nat.pow_succ, Nat.mul_comm]]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      have hlin : Q * r + 1 ≤ (Q + 1) * r := by
        have : (Q + 1) * r = Q * r + r := by ring
        omega
      calc Qv.natAbs * Qden0 ^ r
          ≤ Qv.natAbs * (wQ ^ (P * r + t) * (wQ + 1) ^ (S * r - Q * r)) := Nat.mul_le_mul_left _ hden_le
        _ ≤ (Q * r + 1) * (wQ + 9) ^ (S * r + (P * r + t)) := hQbd
        _ ≤ ((Q + 1) * r) * ((wQ + 9) * Qnum0 ^ r) := Nat.mul_le_mul hlin hnum_le
        _ = (Q + 1) * (wQ + 9) * r * Qnum0 ^ r := by ring
    have hQQden_eq : QQ_den ^ r = Qden0 ^ r * K_num ^ r := by
      dsimp [QQ_den, Qden0]; rw [Nat.mul_pow]
    have hQQnum_eq : QQ_num ^ r = Qnum0 ^ r * K_den ^ r := by
      dsimp [QQ_num, Qnum0]; rw [Nat.mul_pow]
    rw [hQQden_eq, hQQnum_eq]
    calc 2 ^ M * (Qden0 ^ r * K_num ^ r)
        ≤ 2 ^ M * (Qden0 ^ r * (D_poly * r ^ 3 * D * K_den ^ r)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hD_lb)
      _ = (2 ^ M * D) * (Qden0 ^ r * D_poly * r ^ 3 * K_den ^ r) := by ring
      _ ≤ (2 * 3 ^ (2 * S) * u * Qv.natAbs) * (Qden0 ^ r * D_poly * r ^ 3 * K_den ^ r) :=
            Nat.mul_le_mul_right _ hbr2
      _ = 2 * 3 ^ (2 * S) * u * D_poly * r ^ 3 * (Qv.natAbs * Qden0 ^ r) * K_den ^ r := by ring
      _ ≤ 2 * 3 ^ (2 * S) * u * D_poly * r ^ 3 * ((Q + 1) * (wQ + 9) * r * Qnum0 ^ r) * K_den ^ r :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hQ_clean)
      _ = KQ * r ^ 4 * u * (Qnum0 ^ r * K_den ^ r) := by dsimp [KQ]; ring

private theorem pow2_gt_pow4_from (C T₀ : Nat) (hT : 6 ≤ T₀) (hbase : C * (T₀ + 1) ^ 4 < 2 ^ T₀) :
    ∀ t : Nat, T₀ ≤ t → C * (t + 1) ^ 4 < 2 ^ t := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hlt : T₀ ≤ t
    · have h1 := ih hlt
      have h2 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
      have h78 : 7 * (t + 2) ≤ 8 * (t + 1) := by omega
      have h78p : 7 ^ 4 * (t + 2) ^ 4 ≤ 8 ^ 4 * (t + 1) ^ 4 := by
        have := Nat.pow_le_pow_left h78 4
        rwa [Nat.mul_pow, Nat.mul_pow] at this
      have h87 : 8 ^ 4 ≤ 2 * 7 ^ 4 := by decide
      have hpow4 : (t + 2) ^ 4 ≤ 2 * (t + 1) ^ 4 := by
        have hmul : 7 ^ 4 * (t + 2) ^ 4 ≤ 7 ^ 4 * (2 * (t + 1) ^ 4) := by
          calc 7 ^ 4 * (t + 2) ^ 4 ≤ 8 ^ 4 * (t + 1) ^ 4 := h78p
            _ ≤ (2 * 7 ^ 4) * (t + 1) ^ 4 := Nat.mul_le_mul_right _ h87
            _ = 7 ^ 4 * (2 * (t + 1) ^ 4) := by ac_rfl
        exact Nat.le_of_mul_le_mul_left hmul (by decide)
      have h3 : C * (t + 1 + 1) ^ 4 ≤ 2 * (C * (t + 1) ^ 4) := by
        calc C * (t + 1 + 1) ^ 4 ≤ C * (2 * (t + 1) ^ 4) := Nat.mul_le_mul_left C hpow4
          _ = 2 * (C * (t + 1) ^ 4) := by ac_rfl
      rw [h2]; omega
    · have heq : T₀ = t + 1 := by omega
      subst heq; exact hbase

private theorem pow51_36 : 2 * 50 ^ 36 ≤ 51 ^ 36 := by decide

private theorem pow_absorb_51_50_pow4 (A B K e T₀ r : Nat)
    (hBpos : 0 < B) (he : 1 ≤ e) (hT : 6 ≤ T₀)
    (hratio : 51 * B ≤ 50 * A)
    (hbase : K * (36 * e * (T₀ + 1)) ^ 4 < 2 ^ T₀)
    (hr : 36 * e * T₀ ≤ r)
    (hineq : A ^ r ≤ (K * r ^ 4) ^ e * B ^ r) : False := by
  have h1 : (51 * B) ^ r ≤ (50 * A) ^ r := Nat.pow_le_pow_left hratio r
  rw [Nat.mul_pow, Nat.mul_pow] at h1
  have h2 : 51 ^ r * B ^ r ≤ 50 ^ r * ((K * r ^ 4) ^ e * B ^ r) :=
    Nat.le_trans h1 (Nat.mul_le_mul_left (50 ^ r) hineq)
  have hBpow : 0 < B ^ r := Nat.pow_pos hBpos
  have h3 : 51 ^ r ≤ 50 ^ r * (K * r ^ 4) ^ e := by
    have : 51 ^ r * B ^ r ≤ (50 ^ r * (K * r ^ 4) ^ e) * B ^ r := by
      simpa [Nat.mul_assoc] using h2
    exact Nat.le_of_mul_le_mul_right this hBpow
  set t := r / (36 * e)
  have ht : T₀ ≤ t := by
    dsimp [t]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hr)
  have hmul_le : 36 * (e * t) ≤ r := by
    have : (36 * e) * t ≤ r := Nat.mul_div_le r (36 * e)
    simpa [Nat.mul_assoc] using this
  have h51_ge : 2 ^ (e * t) * 50 ^ r ≤ 51 ^ r := by
    have hstep1 : (2 * 50 ^ 36) ^ (e * t) ≤ (51 ^ 36) ^ (e * t) :=
      Nat.pow_le_pow_left pow51_36 (e * t)
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hstep1
    have hrem : 50 ^ (r - 36 * (e * t)) ≤ 51 ^ (r - 36 * (e * t)) :=
      Nat.pow_le_pow_left (by decide) _
    have hcomb := Nat.mul_le_mul hstep1 hrem
    have he50 : 50 ^ (36 * (e * t)) * 50 ^ (r - 36 * (e * t)) = 50 ^ r := by
      rw [← Nat.pow_add, show 36 * (e * t) + (r - 36 * (e * t)) = r by omega]
    have he51 : 51 ^ (36 * (e * t)) * 51 ^ (r - 36 * (e * t)) = 51 ^ r := by
      rw [← Nat.pow_add, show 36 * (e * t) + (r - 36 * (e * t)) = r by omega]
    calc 2 ^ (e * t) * 50 ^ r
        = 2 ^ (e * t) * (50 ^ (36 * (e * t)) * 50 ^ (r - 36 * (e * t))) := by rw [he50]
      _ = 2 ^ (e * t) * 50 ^ (36 * (e * t)) * 50 ^ (r - 36 * (e * t)) := by ac_rfl
      _ ≤ 51 ^ (36 * (e * t)) * 51 ^ (r - 36 * (e * t)) := hcomb
      _ = 51 ^ r := he51
  have h4 : (2 ^ t) ^ e * 50 ^ r ≤ (K * r ^ 4) ^ e * 50 ^ r := by
    rw [← Nat.pow_mul, Nat.mul_comm t e]
    calc 2 ^ (e * t) * 50 ^ r ≤ 51 ^ r := h51_ge
      _ ≤ 50 ^ r * (K * r ^ 4) ^ e := h3
      _ = (K * r ^ 4) ^ e * 50 ^ r := Nat.mul_comm _ _
  have h5 : (2 ^ t) ^ e ≤ (K * r ^ 4) ^ e := Nat.le_of_mul_le_mul_right h4 (Nat.pow_pos (by decide))
  have hr_lt : r < 36 * e * (t + 1) := by
    dsimp [t]
    have hdiv := Nat.div_add_mod r (36 * e)
    have hmod := Nat.mod_lt r (by omega : 0 < 36 * e)
    have hdist : 36 * e * (r / (36 * e) + 1) = 36 * e * (r / (36 * e)) + 36 * e := by
      rw [Nat.mul_add, Nat.mul_one]
    omega
  have hbase' : (K * (36 * e) ^ 4) * (T₀ + 1) ^ 4 < 2 ^ T₀ := by
    rw [Nat.mul_pow (36 * e) (T₀ + 1)] at hbase
    simpa [Nat.mul_assoc] using hbase
  have hKr_lt : K * r ^ 4 < 2 ^ t := by
    have hgt := pow2_gt_pow4_from (K * (36 * e) ^ 4) T₀ hT hbase' t ht
    have hr4 : r ^ 4 ≤ (36 * e * (t + 1)) ^ 4 := Nat.pow_le_pow_left (Nat.le_of_lt hr_lt) 4
    have hmul : K * r ^ 4 ≤ K * (36 * e * (t + 1)) ^ 4 := Nat.mul_le_mul_left K hr4
    rw [Nat.mul_pow (36 * e) (t + 1)] at hmul
    have hassoc : K * ((36 * e) ^ 4 * (t + 1) ^ 4) = K * (36 * e) ^ 4 * (t + 1) ^ 4 := by ac_rfl
    omega
  have hpow_lt : (K * r ^ 4) ^ e < (2 ^ t) ^ e := Nat.pow_lt_pow_left hKr_lt (by omega)
  omega

private theorem pade_lyap_step
    (ln ld hn hd un ud S P Q uP wP wQ K_num K_den D_poly T1 T2 T3 T4 k : Nat)
    (hln : 1 ≤ ln) (hhn : 1 ≤ hn) (_hun : 1 ≤ un) (hud : 1 ≤ ud)
    (hld : ld ≤ 3 * ln) (hQ : Q < S)
    (huP : 1 ≤ uP) (hwP : 1 ≤ wP) (hwQ : 1 ≤ wQ)
    (_hKn : 1 ≤ K_num) (hKd : 1 ≤ K_den) (hDp : 1 ≤ D_poly)
    (hT1 : 6 ≤ T1) (hT2 : 6 ≤ T2) (hT3 : 6 ≤ T3) (hT4 : 6 ≤ T4)
    (h23_u : 2 ^ (ud + un) ≤ 3 ^ ud)
    (hlo : ln * evIdx k ≤ ld * gap k)
    (hhi : hd * gap k ≤ hn * evIdx k)
    (hr_big : 6000000 ≤ gap k / (2 * S))
    (hD_ex : ∀ r, 1 ≤ r → ∀ t ≤ 1, ∃ D : Nat, D % 2 = 1 ∧
      ((D : Int) ∣ padeP (S * r) (P * r + t) (Q * r) (-8)) ∧
      ((D : Int) ∣ padeQ (S * r) (P * r + t) (Q * r) (-8)) ∧
      K_num ^ r ≤ D_poly * r ^ 3 * D * K_den ^ r)
    (hc0 : 5 * (uP + 8 * wP) * (2 ^ (S + P) * uP ^ (S - Q) * (uP + 9 * wP) ^ Q * wP ^ P) ≤
           uP * (10 ^ (S - Q) * (uP + 8 * wP) ^ (S + P)))
    (hc1 : 51 * ((uP + 8 * wP) ^ (S + P) * K_den) ≤
           50 * ((uP ^ (S - Q) * (uP + 9 * wP) ^ Q * wP ^ P * K_num) * 2 ^ (3 * (P + Q))))
    (hc2 : 51 * (((wQ + 9) ^ (S + P) * K_den) ^ ln * 3 ^ (2 * S * ld)) ≤
           50 * (((wQ ^ P * (wQ + 1) ^ (S - Q) * K_num) ^ ln) * 2 ^ (3 * (P + Q) * ln + 2 * S * (ld + ln))))
    (hc3 : 51 * (((uP + 8 * wP) ^ (S + P) * K_den) ^ (ud * hn)) ≤
           50 * (((uP ^ (S - Q) * (uP + 9 * wP) ^ Q * wP ^ P * K_num) ^ (ud * hn)) * 2 ^ (2 * S * un * (hn + hd))))
    (hc4 : 51 * (3 ^ (2 * S * ud * ld) * ((wQ + 9) ^ (S + P) * K_den) ^ (ud * ln)) ≤
           50 * (2 ^ (2 * S * (ud + un) * (ld + ln)) * ((wQ ^ P * (wQ + 1) ^ (S - Q) * K_num) ^ (ud * ln))))
    (ht1 : (2 * uP * (S + P + 1) * D_poly) * (36 * 1 * (T1 + 1)) ^ 4 < 2 ^ T1)
    (ht2 : (24 * (2 * (Q + 1) * (wQ + 9) * 3 ^ (2 * S) * D_poly) * 3 ^ (6 * S)) * (36 * ln * (T2 + 1)) ^ 4 < 2 ^ T2)
    (ht3 : (2 * uP * (S + P + 1) * D_poly) * (36 * (ud * hn) * (T3 + 1)) ^ 4 < 2 ^ T3)
    (ht4 : (24 * (2 * (Q + 1) * (wQ + 9) * 3 ^ (2 * S) * D_poly) * 3 ^ (6 * S)) * (36 * (ud * ln) * (T4 + 1)) ^ 4 < 2 ^ T4)
    (hr1 : 36 * 1 * T1 ≤ 6000000)
    (hr2 : 36 * ln * T2 ≤ 6000000)
    (hr3 : 36 * (ud * hn) * T3 ≤ 6000000)
    (hr4 : 36 * (ud * ln) * T4 ≤ 6000000) :
    ud * gap (k + 1) ≤ un * evIdx (k + 1) := by
  by_contra hbad
  have hgt : un * evIdx (k + 1) < ud * gap (k + 1) := by omega
  set r := gap k / (2 * S)
  set δ := gap k % (2 * S)
  have hr : 1 ≤ r := by omega
  have hSpos : 0 < 2 * S := by omega
  have hdk_eq : gap k = 2 * S * r + δ := (Nat.div_add_mod (gap k) (2 * S)).symm
  have hδ : δ < 2 * S := Nat.mod_lt (gap k) hSpos
  have hsyr := syracuse_eq k
  rw [hdk_eq] at hsyr
  have hsplit := pade_2adic_kummer_split S P Q r δ (cof k) (gap (k + 1)) (cof (k + 1))
    uP wP wQ K_num K_den D_poly hQ hr hδ huP hwP hwQ hDp hc0 (hD_ex r hr) hsyr
  set M := min (gap (k + 1)) (3 * (P + Q) * r + 3)
  set PP_num := (uP + 8 * wP) ^ (S + P) * K_den
  set PP_den := uP ^ (S - Q) * (uP + 9 * wP) ^ Q * wP ^ P * K_num
  set QQ_num := (wQ + 9) ^ (S + P) * K_den
  set QQ_den := wQ ^ P * (wQ + 1) ^ (S - Q) * K_num
  set KP := 2 * uP * (S + P + 1) * D_poly
  set KQ := 2 * (Q + 1) * (wQ + 9) * 3 ^ (2 * S) * D_poly
  have hPP_pos : 0 < PP_num := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  have hQQ_pos : 0 < QQ_num := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  by_cases hMcase : gap (k + 1) ≤ 3 * (P + Q) * r + 3
  · have hMeq : M = gap (k + 1) := Nat.min_eq_left hMcase
    rw [hMeq] at hsplit
    cases hsplit with
    | inl hP =>
      have hM_lb : 2 * S * un * (hn + hd) * r ≤ ud * hn * gap (k + 1) := by
        have hstep1 : un * (hn * evIdx (k + 1)) ≤ ud * hn * gap (k + 1) := by
          have h1 := Nat.mul_le_mul_left hn (Nat.le_of_lt hgt)
          calc un * (hn * evIdx (k + 1)) = hn * (un * evIdx (k + 1)) := by ring
            _ ≤ hn * (ud * gap (k + 1)) := h1
            _ = ud * hn * gap (k + 1) := by ring
        have hstep2 : (hn + hd) * gap k ≤ hn * evIdx (k + 1) := by
          rw [evIdx_succ, Nat.mul_add, Nat.add_mul]
          omega
        have h2Sr : 2 * S * r ≤ gap k := by omega
        calc 2 * S * un * (hn + hd) * r
            = un * ((hn + hd) * (2 * S * r)) := by ring
          _ ≤ un * ((hn + hd) * gap k) := Nat.mul_le_mul_left un (Nat.mul_le_mul_left _ h2Sr)
          _ ≤ un * (hn * evIdx (k + 1)) := Nat.mul_le_mul_left un hstep2
          _ ≤ ud * hn * gap (k + 1) := hstep1
      have hpowP := Nat.pow_le_pow_left hP (ud * hn)
      have hpowP' : 2 ^ (gap (k + 1) * (ud * hn)) * PP_den ^ (r * (ud * hn)) ≤
          (KP * r ^ 4) ^ (ud * hn) * PP_num ^ (r * (ud * hn)) := by
        have h1 : (2 ^ gap (k + 1) * PP_den ^ r) ^ (ud * hn) =
            2 ^ (gap (k + 1) * (ud * hn)) * PP_den ^ (r * (ud * hn)) := by
          rw [Nat.mul_pow (2 ^ gap (k + 1)) (PP_den ^ r), ← Nat.pow_mul 2, ← Nat.pow_mul PP_den]
        have h2 : (KP * r ^ 4 * PP_num ^ r) ^ (ud * hn) =
            (KP * r ^ 4) ^ (ud * hn) * PP_num ^ (r * (ud * hn)) := by
          rw [Nat.mul_pow (KP * r ^ 4) (PP_num ^ r), ← Nat.pow_mul PP_num]
        rw [← h1, ← h2]
        exact hpowP
      have h2exp : (2 ^ (2 * S * un * (hn + hd))) ^ r ≤ 2 ^ (gap (k + 1) * (ud * hn)) := by
        rw [← Nat.pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_comm (gap (k + 1))]; exact hM_lb)
      have hineq : (PP_den ^ (ud * hn) * 2 ^ (2 * S * un * (hn + hd))) ^ r ≤
          (KP * r ^ 4) ^ (ud * hn) * (PP_num ^ (ud * hn)) ^ r := by
        rw [Nat.mul_pow (PP_den ^ (ud * hn)) (2 ^ (2 * S * un * (hn + hd))),
            ← Nat.pow_mul PP_den, ← Nat.pow_mul PP_num]
        calc PP_den ^ (ud * hn * r) * (2 ^ (2 * S * un * (hn + hd))) ^ r
            ≤ PP_den ^ (ud * hn * r) * 2 ^ (gap (k + 1) * (ud * hn)) := Nat.mul_le_mul_left _ h2exp
          _ = 2 ^ (gap (k + 1) * (ud * hn)) * PP_den ^ (r * (ud * hn)) := by
              rw [Nat.mul_comm (ud * hn) r, Nat.mul_comm]
          _ ≤ (KP * r ^ 4) ^ (ud * hn) * PP_num ^ (r * (ud * hn)) := hpowP'
          _ = (KP * r ^ 4) ^ (ud * hn) * PP_num ^ (ud * hn * r) := by rw [Nat.mul_comm r (ud * hn)]
      exact pow_absorb_51_50_pow4
        (PP_den ^ (ud * hn) * 2 ^ (2 * S * un * (hn + hd)))
        (PP_num ^ (ud * hn)) KP (ud * hn) T3 r
        (Nat.pow_pos hPP_pos) (Nat.mul_pos hud hhn) hT3 hc3 ht3 (by omega) hineq
    | inr hQ =>
      have hht := syracuse_height_lt k
      have hQ_ud : 2 ^ (un * evIdx (k + 1)) * QQ_den ^ (ud * r) ≤
          (KQ * r ^ 4) ^ ud * (cof k) ^ ud * QQ_num ^ (ud * r) := by
        have hraw := Nat.pow_le_pow_left hQ ud
        have hL : (2 ^ gap (k + 1) * QQ_den ^ r) ^ ud =
            2 ^ (ud * gap (k + 1)) * QQ_den ^ (ud * r) := by
          rw [Nat.mul_pow (2 ^ gap (k + 1)) (QQ_den ^ r), ← Nat.pow_mul 2, ← Nat.pow_mul QQ_den,
              Nat.mul_comm (gap (k + 1)) ud, Nat.mul_comm r ud]
        have hR : (KQ * r ^ 4 * cof k * QQ_num ^ r) ^ ud =
            (KQ * r ^ 4) ^ ud * (cof k) ^ ud * QQ_num ^ (ud * r) := by
          rw [Nat.mul_pow (KQ * r ^ 4 * cof k) (QQ_num ^ r),
              Nat.mul_pow (KQ * r ^ 4) (cof k), ← Nat.pow_mul QQ_num, Nat.mul_comm r ud]
        rw [hL, hR] at hraw
        have h2le : 2 ^ (un * evIdx (k + 1)) ≤ 2 ^ (ud * gap (k + 1)) :=
          Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hgt)
        exact Nat.le_trans (Nat.mul_le_mul_right _ h2le) hraw
      have hht_ud : (2 ^ evIdx (k + 1)) ^ ud * (cof k) ^ ud ≤ 24 ^ ud * 3 ^ (ud * evIdx k) := by
        have h1 := Nat.pow_le_pow_left (Nat.le_of_lt hht) ud
        rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul 3, Nat.mul_comm (evIdx k) ud] at h1
        exact h1
      have hcomb_ud : 2 ^ ((ud + un) * evIdx (k + 1)) * QQ_den ^ (ud * r) ≤
          (24 * KQ * r ^ 4) ^ ud * 3 ^ (ud * evIdx k) * QQ_num ^ (ud * r) := by
        have hm := Nat.mul_le_mul_left ((2 ^ evIdx (k + 1)) ^ ud) hQ_ud
        have hL : (2 ^ evIdx (k + 1)) ^ ud * (2 ^ (un * evIdx (k + 1)) * QQ_den ^ (ud * r)) =
            2 ^ ((ud + un) * evIdx (k + 1)) * QQ_den ^ (ud * r) := by
          rw [← Nat.pow_mul 2, Nat.mul_comm (evIdx (k + 1)) ud, ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.add_mul]
        have hR : (2 ^ evIdx (k + 1)) ^ ud * ((KQ * r ^ 4) ^ ud * (cof k) ^ ud * QQ_num ^ (ud * r)) ≤
            (24 * KQ * r ^ 4) ^ ud * 3 ^ (ud * evIdx k) * QQ_num ^ (ud * r) := by
          calc (2 ^ evIdx (k + 1)) ^ ud * ((KQ * r ^ 4) ^ ud * (cof k) ^ ud * QQ_num ^ (ud * r))
              = (KQ * r ^ 4) ^ ud * ((2 ^ evIdx (k + 1)) ^ ud * (cof k) ^ ud) * QQ_num ^ (ud * r) := by ring
            _ ≤ (KQ * r ^ 4) ^ ud * (24 ^ ud * 3 ^ (ud * evIdx k)) * QQ_num ^ (ud * r) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hht_ud)
            _ = (24 * KQ * r ^ 4) ^ ud * 3 ^ (ud * evIdx k) * QQ_num ^ (ud * r) := by
                have : (24 * KQ * r ^ 4) ^ ud = 24 ^ ud * (KQ * r ^ 4) ^ ud := by
                  rw [show 24 * KQ * r ^ 4 = 24 * (KQ * r ^ 4) by ac_rfl, Nat.mul_pow]
                rw [this]; ring
        rw [hL] at hm
        exact Nat.le_trans hm hR
      have hpow_ln : 2 ^ ((ud + un) * (ln * evIdx (k + 1))) * QQ_den ^ (ud * ln * r) ≤
          (24 * KQ * r ^ 4) ^ (ud * ln) * 3 ^ (ud * (ln * evIdx k)) * QQ_num ^ (ud * ln * r) := by
        have hraw := Nat.pow_le_pow_left hcomb_ud ln
        have hL : (2 ^ ((ud + un) * evIdx (k + 1)) * QQ_den ^ (ud * r)) ^ ln =
            2 ^ ((ud + un) * (ln * evIdx (k + 1))) * QQ_den ^ (ud * ln * r) := by
          rw [Nat.mul_pow, ← Nat.pow_mul 2, ← Nat.pow_mul QQ_den]
          congr 2 <;> ring
        have hR : ((24 * KQ * r ^ 4) ^ ud * 3 ^ (ud * evIdx k) * QQ_num ^ (ud * r)) ^ ln =
            (24 * KQ * r ^ 4) ^ (ud * ln) * 3 ^ (ud * (ln * evIdx k)) * QQ_num ^ (ud * ln * r) := by
          rw [Nat.mul_pow ((24 * KQ * r ^ 4) ^ ud * 3 ^ (ud * evIdx k)) (QQ_num ^ (ud * r)),
              Nat.mul_pow ((24 * KQ * r ^ 4) ^ ud) (3 ^ (ud * evIdx k)),
              ← Nat.pow_mul (24 * KQ * r ^ 4), ← Nat.pow_mul 3, ← Nat.pow_mul QQ_num,
              show ud * evIdx k * ln = ud * (ln * evIdx k) by ring,
              show ud * r * ln = ud * ln * r by ring]
        rw [← hL, ← hR]
        exact hraw
      set Δ := ld * gap k - ln * evIdx k
      have hΔ_eq : Δ + ln * evIdx k = ld * gap k := by omega
      have h23_Δ : 2 ^ ((ud + un) * Δ) ≤ 3 ^ (ud * Δ) := by
        rw [Nat.pow_mul 2, Nat.pow_mul 3]
        exact Nat.pow_le_pow_left h23_u Δ
      have hshift : 2 ^ ((ud + un) * (ld + ln) * gap k) * QQ_den ^ (ud * ln * r) ≤
          (24 * KQ * r ^ 4) ^ (ud * ln) * 3 ^ (ud * ld * gap k) * QQ_num ^ (ud * ln * r) := by
        have hm := Nat.mul_le_mul_left (2 ^ ((ud + un) * Δ)) hpow_ln
        have hL : 2 ^ ((ud + un) * Δ) * (2 ^ ((ud + un) * (ln * evIdx (k + 1))) * QQ_den ^ (ud * ln * r)) =
            2 ^ ((ud + un) * (ld + ln) * gap k) * QQ_den ^ (ud * ln * r) := by
          rw [← Nat.mul_assoc, ← Nat.pow_add 2]
          congr 2
          rw [evIdx_succ]
          have : (ud + un) * Δ + (ud + un) * (ln * (evIdx k + gap k)) =
              (ud + un) * ((Δ + ln * evIdx k) + ln * gap k) := by ring
          rw [this, hΔ_eq]; ring
        have hR : 2 ^ ((ud + un) * Δ) * ((24 * KQ * r ^ 4) ^ (ud * ln) * 3 ^ (ud * (ln * evIdx k)) * QQ_num ^ (ud * ln * r)) ≤
            (24 * KQ * r ^ 4) ^ (ud * ln) * 3 ^ (ud * ld * gap k) * QQ_num ^ (ud * ln * r) := by
          calc 2 ^ ((ud + un) * Δ) * ((24 * KQ * r ^ 4) ^ (ud * ln) * 3 ^ (ud * (ln * evIdx k)) * QQ_num ^ (ud * ln * r))
              = (24 * KQ * r ^ 4) ^ (ud * ln) * (2 ^ ((ud + un) * Δ) * 3 ^ (ud * (ln * evIdx k))) * QQ_num ^ (ud * ln * r) := by ring
            _ ≤ (24 * KQ * r ^ 4) ^ (ud * ln) * (3 ^ (ud * Δ) * 3 ^ (ud * (ln * evIdx k))) * QQ_num ^ (ud * ln * r) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h23_Δ))
            _ = (24 * KQ * r ^ 4) ^ (ud * ln) * 3 ^ (ud * ld * gap k) * QQ_num ^ (ud * ln * r) := by
                rw [← Nat.pow_add 3]
                congr 2
                have : ud * Δ + ud * (ln * evIdx k) = ud * (Δ + ln * evIdx k) := by ring
                rw [this, hΔ_eq]; ring
        rw [hL] at hm
        exact Nat.le_trans hm hR
      have h2_gap : 2 ^ (2 * S * (ud + un) * (ld + ln) * r) ≤ 2 ^ ((ud + un) * (ld + ln) * gap k) := by
        apply Nat.pow_le_pow_right (by decide)
        have h2Sr : 2 * S * r ≤ gap k := by omega
        calc 2 * S * (ud + un) * (ld + ln) * r = (ud + un) * (ld + ln) * (2 * S * r) := by ring
          _ ≤ (ud + un) * (ld + ln) * gap k := Nat.mul_le_mul_left _ h2Sr
      have h3_gap : 3 ^ (ud * ld * gap k) ≤ (3 ^ (6 * S)) ^ (ud * ln) * 3 ^ (2 * S * ud * ld * r) := by
        have h1 : ud * ld * gap k ≤ 6 * S * (ud * ln) + 2 * S * ud * ld * r := by
          have hdk' : ud * ld * gap k = 2 * S * ud * ld * r + ud * (ld * δ) := by rw [hdk_eq]; ring
          have hldδ : ld * δ ≤ 3 * ln * (2 * S) := Nat.mul_le_mul hld (by omega)
          have hmul : ud * (ld * δ) ≤ ud * (3 * ln * (2 * S)) := Nat.mul_le_mul_left ud hldδ
          have heq6 : ud * (3 * ln * (2 * S)) = 6 * S * (ud * ln) := by ring
          omega
        rw [← Nat.pow_mul 3, ← Nat.pow_add 3]
        exact Nat.pow_le_pow_right (by decide) h1
      have hineq : (2 ^ (2 * S * (ud + un) * (ld + ln)) * QQ_den ^ (ud * ln)) ^ r ≤
          (24 * KQ * 3 ^ (6 * S) * r ^ 4) ^ (ud * ln) * (3 ^ (2 * S * ud * ld) * QQ_num ^ (ud * ln)) ^ r := by
        rw [Nat.mul_pow (2 ^ (2 * S * (ud + un) * (ld + ln))) (QQ_den ^ (ud * ln)),
            Nat.mul_pow (3 ^ (2 * S * ud * ld)) (QQ_num ^ (ud * ln)),
            ← Nat.pow_mul 2, ← Nat.pow_mul QQ_den, ← Nat.pow_mul 3, ← Nat.pow_mul QQ_num]
        calc 2 ^ (2 * S * (ud + un) * (ld + ln) * r) * QQ_den ^ (ud * ln * r)
            ≤ 2 ^ ((ud + un) * (ld + ln) * gap k) * QQ_den ^ (ud * ln * r) := Nat.mul_le_mul_right _ h2_gap
          _ ≤ (24 * KQ * r ^ 4) ^ (ud * ln) * 3 ^ (ud * ld * gap k) * QQ_num ^ (ud * ln * r) := hshift
          _ ≤ (24 * KQ * r ^ 4) ^ (ud * ln) * ((3 ^ (6 * S)) ^ (ud * ln) * 3 ^ (2 * S * ud * ld * r)) * QQ_num ^ (ud * ln * r) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3_gap)
          _ = (24 * KQ * 3 ^ (6 * S) * r ^ 4) ^ (ud * ln) * (3 ^ (2 * S * ud * ld * r) * QQ_num ^ (ud * ln * r)) := by
              have hK : (24 * KQ * 3 ^ (6 * S) * r ^ 4) ^ (ud * ln) =
                  (24 * KQ * r ^ 4) ^ (ud * ln) * (3 ^ (6 * S)) ^ (ud * ln) := by
                rw [show 24 * KQ * 3 ^ (6 * S) * r ^ 4 = (24 * KQ * r ^ 4) * 3 ^ (6 * S) by ring, Nat.mul_pow]
              rw [hK]; ring
      exact pow_absorb_51_50_pow4
        (2 ^ (2 * S * (ud + un) * (ld + ln)) * QQ_den ^ (ud * ln))
        (3 ^ (2 * S * ud * ld) * QQ_num ^ (ud * ln))
        (24 * KQ * 3 ^ (6 * S)) (ud * ln) T4 r
        (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hQQ_pos))
        (Nat.mul_pos hud hln) hT4 hc4 ht4 (by omega) hineq
  · have hMeq : M = 3 * (P + Q) * r + 3 := Nat.min_eq_right (by omega)
    rw [hMeq] at hsplit
    have h2M_ge : 2 ^ (3 * (P + Q) * r) ≤ 2 ^ (3 * (P + Q) * r + 3) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    cases hsplit with
    | inl hP =>
      have hineq : (PP_den * 2 ^ (3 * (P + Q))) ^ r ≤ (KP * r ^ 4) ^ 1 * PP_num ^ r := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.pow_one]
        calc PP_den ^ r * 2 ^ (3 * (P + Q) * r)
            = 2 ^ (3 * (P + Q) * r) * PP_den ^ r := Nat.mul_comm _ _
          _ ≤ 2 ^ (3 * (P + Q) * r + 3) * PP_den ^ r := Nat.mul_le_mul_right _ h2M_ge
          _ ≤ KP * r ^ 4 * PP_num ^ r := hP
      exact pow_absorb_51_50_pow4
        (PP_den * 2 ^ (3 * (P + Q))) PP_num KP 1 T1 r
        hPP_pos (by decide) hT1 hc1 ht1 (by omega) hineq
    | inr hQ =>
      have hht := syracuse_height_lt k
      have hht_ln : (2 ^ evIdx (k + 1) * cof k) ^ ln ≤ (24 * 3 ^ evIdx k) ^ ln :=
        Nat.pow_le_pow_left (Nat.le_of_lt hht) ln
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul 2, ← Nat.pow_mul 3, evIdx_succ] at hht_ln
      have hu_bound : 2 ^ ((ld + ln) * gap k) * (cof k) ^ ln ≤ 24 ^ ln * 3 ^ (ld * gap k) := by
        have hgap_exp : (evIdx k + gap k) * ln = evIdx k * ln + ln * gap k := by ring
        rw [hgap_exp, Nat.pow_add 2] at hht_ln
        have hΔ : evIdx k * ln ≤ ld * gap k := by rw [Nat.mul_comm]; exact hlo
        set Δ := ld * gap k - evIdx k * ln
        have h23 : 2 ^ Δ ≤ 3 ^ Δ := Nat.pow_le_pow_left (by decide) Δ
        have hm := Nat.mul_le_mul_left (2 ^ Δ) hht_ln
        have hL : 2 ^ Δ * (2 ^ (evIdx k * ln) * 2 ^ (ln * gap k) * cof k ^ ln) =
            2 ^ (ld * gap k) * 2 ^ (ln * gap k) * cof k ^ ln := by
          calc 2 ^ Δ * (2 ^ (evIdx k * ln) * 2 ^ (ln * gap k) * cof k ^ ln)
              = (2 ^ Δ * 2 ^ (evIdx k * ln)) * 2 ^ (ln * gap k) * cof k ^ ln := by ac_rfl
            _ = 2 ^ (ld * gap k) * 2 ^ (ln * gap k) * cof k ^ ln := by
                rw [← Nat.pow_add, show Δ + evIdx k * ln = ld * gap k by omega]
        have hR : 2 ^ Δ * (24 ^ ln * 3 ^ (evIdx k * ln)) ≤ 24 ^ ln * 3 ^ (ld * gap k) := by
          calc 2 ^ Δ * (24 ^ ln * 3 ^ (evIdx k * ln))
              = 24 ^ ln * (2 ^ Δ * 3 ^ (evIdx k * ln)) := by ac_rfl
            _ ≤ 24 ^ ln * (3 ^ Δ * 3 ^ (evIdx k * ln)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h23)
            _ = 24 ^ ln * 3 ^ (ld * gap k) := by
                rw [← Nat.pow_add, show Δ + evIdx k * ln = ld * gap k by omega]
        rw [hL, ← Nat.pow_add 2, ← Nat.add_mul] at hm
        exact Nat.le_trans hm hR
      have hQ_trim : 2 ^ (3 * (P + Q) * r) * QQ_den ^ r ≤ KQ * r ^ 4 * cof k * QQ_num ^ r :=
        Nat.le_trans (Nat.mul_le_mul_right _ h2M_ge) hQ
      have hQ_ln : 2 ^ (3 * (P + Q) * r * ln) * QQ_den ^ (r * ln) ≤
          (KQ * r ^ 4) ^ ln * (cof k) ^ ln * QQ_num ^ (r * ln) := by
        have hraw := Nat.pow_le_pow_left hQ_trim ln
        have hL : (2 ^ (3 * (P + Q) * r) * QQ_den ^ r) ^ ln =
            2 ^ (3 * (P + Q) * r * ln) * QQ_den ^ (r * ln) := by
          rw [Nat.mul_pow (2 ^ (3 * (P + Q) * r)) (QQ_den ^ r), ← Nat.pow_mul 2, ← Nat.pow_mul QQ_den]
        have hR : (KQ * r ^ 4 * cof k * QQ_num ^ r) ^ ln =
            (KQ * r ^ 4) ^ ln * (cof k) ^ ln * QQ_num ^ (r * ln) := by
          rw [Nat.mul_pow (KQ * r ^ 4 * cof k) (QQ_num ^ r), Nat.mul_pow (KQ * r ^ 4) (cof k), ← Nat.pow_mul QQ_num]
        rw [← hL, ← hR]
        exact hraw
      have h2_gap : 2 ^ (2 * S * (ld + ln) * r) ≤ 2 ^ ((ld + ln) * gap k) := by
        apply Nat.pow_le_pow_right (by decide)
        have : 2 * S * r ≤ gap k := by omega
        calc 2 * S * (ld + ln) * r = (ld + ln) * (2 * S * r) := by ac_rfl
          _ ≤ (ld + ln) * gap k := Nat.mul_le_mul_left _ this
      have h3_gap : 3 ^ (ld * gap k) ≤ (3 ^ (6 * S)) ^ ln * 3 ^ (2 * S * ld * r) := by
        have h1 : ld * gap k ≤ 6 * S * ln + 2 * S * ld * r := by
          have : ld * gap k = ld * (2 * S * r) + ld * δ := by rw [hdk_eq, Nat.mul_add]
          have h2 : ld * δ ≤ 3 * ln * (2 * S) := Nat.mul_le_mul hld (by omega)
          have h3 : 3 * ln * (2 * S) = 6 * S * ln := by ac_rfl
          have h4 : ld * (2 * S * r) = 2 * S * ld * r := by ac_rfl
          omega
        rw [← Nat.pow_mul 3, ← Nat.pow_add 3]
        exact Nat.pow_le_pow_right (by decide) h1
      have hcomb := Nat.mul_le_mul hQ_ln hu_bound
      have hcancel :
          2 ^ ((3 * (P + Q) * ln + 2 * S * (ld + ln)) * r) * QQ_den ^ (ln * r) ≤
          (24 * KQ * 3 ^ (6 * S) * r ^ 4) ^ ln * (QQ_num ^ (ln * r) * 3 ^ (2 * S * ld * r)) := by
        have hcof_pos : 0 < (cof k) ^ ln := Nat.pow_pos (by have := (cof_spec k).2; omega)
        have hstep :
            (2 ^ ((3 * (P + Q) * ln + 2 * S * (ld + ln)) * r) * QQ_den ^ (ln * r)) * (cof k) ^ ln ≤
            ((24 * KQ * 3 ^ (6 * S) * r ^ 4) ^ ln * (QQ_num ^ (ln * r) * 3 ^ (2 * S * ld * r))) * (cof k) ^ ln := by
          calc (2 ^ ((3 * (P + Q) * ln + 2 * S * (ld + ln)) * r) * QQ_den ^ (ln * r)) * (cof k) ^ ln
              = (2 ^ (3 * (P + Q) * r * ln) * QQ_den ^ (r * ln)) * (2 ^ (2 * S * (ld + ln) * r) * (cof k) ^ ln) := by
                rw [Nat.add_mul, Nat.pow_add,
                    show 3 * (P + Q) * ln * r = 3 * (P + Q) * r * ln by ac_rfl,
                    show ln * r = r * ln by ac_rfl]; ac_rfl
            _ ≤ (2 ^ (3 * (P + Q) * r * ln) * QQ_den ^ (r * ln)) * (2 ^ ((ld + ln) * gap k) * (cof k) ^ ln) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2_gap)
            _ ≤ ((KQ * r ^ 4) ^ ln * (cof k) ^ ln * QQ_num ^ (r * ln)) * (24 ^ ln * 3 ^ (ld * gap k)) := hcomb
            _ ≤ ((KQ * r ^ 4) ^ ln * (cof k) ^ ln * QQ_num ^ (r * ln)) *
                (24 ^ ln * ((3 ^ (6 * S)) ^ ln * 3 ^ (2 * S * ld * r))) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3_gap)
            _ = ((24 * KQ * 3 ^ (6 * S) * r ^ 4) ^ ln * (QQ_num ^ (ln * r) * 3 ^ (2 * S * ld * r))) * (cof k) ^ ln := by
                have hK : (24 * KQ * 3 ^ (6 * S) * r ^ 4) ^ ln = 24 ^ ln * (KQ * r ^ 4) ^ ln * (3 ^ (6 * S)) ^ ln := by
                  rw [show 24 * KQ * 3 ^ (6 * S) * r ^ 4 = 24 * (KQ * r ^ 4) * 3 ^ (6 * S) by ac_rfl,
                      Nat.mul_pow, Nat.mul_pow]
                rw [hK, show r * ln = ln * r by ac_rfl]; ac_rfl
        exact Nat.le_of_mul_le_mul_right hstep hcof_pos
      have hineq : (QQ_den ^ ln * 2 ^ (3 * (P + Q) * ln + 2 * S * (ld + ln))) ^ r ≤
          (24 * KQ * 3 ^ (6 * S) * r ^ 4) ^ ln * (QQ_num ^ ln * 3 ^ (2 * S * ld)) ^ r := by
        rw [Nat.mul_pow (QQ_den ^ ln) (2 ^ (3 * (P + Q) * ln + 2 * S * (ld + ln))),
            Nat.mul_pow (QQ_num ^ ln) (3 ^ (2 * S * ld)),
            ← Nat.pow_mul QQ_den, ← Nat.pow_mul 2,
            ← Nat.pow_mul QQ_num, ← Nat.pow_mul 3]
        calc QQ_den ^ (ln * r) * 2 ^ ((3 * (P + Q) * ln + 2 * S * (ld + ln)) * r)
            = 2 ^ ((3 * (P + Q) * ln + 2 * S * (ld + ln)) * r) * QQ_den ^ (ln * r) := Nat.mul_comm _ _
          _ ≤ (24 * KQ * 3 ^ (6 * S) * r ^ 4) ^ ln * (QQ_num ^ (ln * r) * 3 ^ (2 * S * ld * r)) := hcancel
      exact pow_absorb_51_50_pow4
        (QQ_den ^ ln * 2 ^ (3 * (P + Q) * ln + 2 * S * (ld + ln)))
        (QQ_num ^ ln * 3 ^ (2 * S * ld))
        (24 * KQ * 3 ^ (6 * S)) ln T2 r
        (Nat.mul_pos (Nat.pow_pos hQQ_pos) (Nat.pow_pos (by decide)))
        hln hT2 hc2 ht2 (by omega) hineq

private theorem pade_lyap_iv01 (k : Nat)
    (hlo : 7 * evIdx k ≤ 20 * gap k)
    (hhi : 8 * gap k ≤ 3 * evIdx k)
    (hbig : 2000000000 ≤ evIdx k) :
    16 * gap (k + 1) ≤ 9 * evIdx (k + 1) := by
  have hdk : 700000000 ≤ gap k := by omega
  have hr_big : 6000000 ≤ gap k / (2 * 6) := by omega
  exact pade_lyap_step 7 20 3 8 9 16 6 6 3 27 7 26
    64 27 840 64 160 89 177 k
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hlo hhi hr_big
    (kummer_D_ex_S112)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)

private theorem pade_lyap_iv02 (k : Nat)
    (hlo : 3 * evIdx k ≤ 8 * gap k)
    (hhi : 34 * gap k ≤ 13 * evIdx k)
    (hbig : 2000000000 ≤ evIdx k) :
    9 * gap (k + 1) ≤ 5 * evIdx (k + 1) := by
  have hdk : 700000000 ≤ gap k := by omega
  have hr_big : 6000000 ≤ gap k / (2 * 39) := by omega
  exact pade_lyap_step 3 8 13 34 5 9 39 35 18 37 8 26
    1 1 1 57 574 87 586 k
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hlo hhi hr_big
    (kummer_D_ex_none 39 35 18)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)

private theorem pade_lyap_iv03 (k : Nat)
    (hlo : 13 * evIdx k ≤ 34 * gap k)
    (hhi : 31 * gap k ≤ 12 * evIdx k)
    (hbig : 2000000000 ≤ evIdx k) :
    20 * gap (k + 1) ≤ 11 * evIdx (k + 1) := by
  have hdk : 700000000 ≤ gap k := by omega
  have hr_big : 6000000 ≤ gap k / (2 * 36) := by omega
  exact pade_lyap_step 13 34 12 31 11 20 36 31 16 5 1 27
    1 1 1 54 544 88 561 k
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hlo hhi hr_big
    (kummer_D_ex_none 36 31 16)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)

private theorem pade_lyap_iv04 (k : Nat)
    (hlo : 12 * evIdx k ≤ 31 * gap k)
    (hhi : 23 * gap k ≤ 9 * evIdx k)
    (hbig : 2000000000 ≤ evIdx k) :
    11 * gap (k + 1) ≤ 6 * evIdx (k + 1) := by
  have hdk : 700000000 ≤ gap k := by omega
  have hr_big : 6000000 ≤ gap k / (2 * 27) := by omega
  exact pade_lyap_step 12 31 9 23 6 11 27 23 12 5 1 27
    1 1 1 53 427 82 441 k
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hlo hhi hr_big
    (kummer_D_ex_none 27 23 12)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)

private theorem pade_lyap_iv05 (k : Nat)
    (hlo : 9 * evIdx k ≤ 23 * gap k)
    (hhi : 5 * gap k ≤ 2 * evIdx k)
    (hbig : 2000000000 ≤ evIdx k) :
    13 * gap (k + 1) ≤ 6 * evIdx (k + 1) := by
  have hdk : 700000000 ≤ gap k := by omega
  have hr_big : 6000000 ≤ gap k / (2 * 41) := by omega
  exact pade_lyap_step 9 23 2 5 6 13 41 27 14 31 4 30
    9682097674043986135887961392000634144516723734032624386048 4927358163989857033661156756479165050404529927057358848 133280 75 623 95 638 k
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hlo hhi hr_big
    (kummer_D_ex_caseA 27 7 (by decide) (by decide))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)

private theorem pade_lyap_iv06 (k : Nat)
    (hlo : 2 * evIdx k ≤ 5 * gap k)
    (hhi : 7 * gap k ≤ 3 * evIdx k)
    (hbig : 2000000000 ≤ evIdx k) :
    13 * gap (k + 1) ≤ 6 * evIdx (k + 1) := by
  have hdk : 700000000 ≤ gap k := by omega
  have hr_big : 6000000 ≤ gap k / (2 * 17) := by omega
  exact pade_lyap_step 2 5 3 7 6 13 17 11 6 31 4 30
    300024184290066432 13311501304026816 10080 70 301 93 316 k
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hlo hhi hr_big
    (kummer_D_ex_caseA 11 3 (by decide) (by decide))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)

private theorem pade_lyap_iv07 (k : Nat)
    (hlo : 3 * evIdx k ≤ 7 * gap k)
    (hhi : 15 * gap k ≤ 7 * evIdx k)
    (hbig : 2000000000 ≤ evIdx k) :
    13 * gap (k + 1) ≤ 6 * evIdx (k + 1) := by
  have hdk : 700000000 ≤ gap k := by omega
  have hr_big : 6000000 ≤ gap k / (2 * 11) := by omega
  exact pade_lyap_step 3 7 7 15 6 13 11 7 4 85 11 29
    1549681956 210827008 2880 69 223 97 238 k
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hlo hhi hr_big
    (kummer_D_ex_caseA 7 2 (by decide) (by decide))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)

private theorem pade_lyap_iv08 (k : Nat)
    (hlo : 7 * evIdx k ≤ 15 * gap k)
    (hhi : 2 * gap k ≤ 1 * evIdx k)
    (hbig : 2000000000 ≤ evIdx k) :
    13 * gap (k + 1) ≤ 6 * evIdx (k + 1) := by
  have hdk : 700000000 ≤ gap k := by omega
  have hr_big : 6000000 ≤ gap k / (2 * 5) := by omega
  exact pade_lyap_step 7 15 1 2 6 13 5 3 2 77 10 25
    256 108 320 64 145 80 161 k
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hlo hhi hr_big
    (kummer_D_ex_caseA 3 1 (by decide) (by decide))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)

private theorem pade_lyap_iv09 (k : Nat)
    (hlo : 1 * evIdx k ≤ 2 * gap k)
    (hhi : 25 * gap k ≤ 13 * evIdx k)
    (hbig : 2000000000 ≤ evIdx k) :
    13 * gap (k + 1) ≤ 6 * evIdx (k + 1) := by
  have hdk : 700000000 ≤ gap k := by omega
  have hr_big : 6000000 ≤ gap k / (2 * 14) := by omega
  exact pade_lyap_step 1 2 13 25 6 13 14 8 6 23 3 22
    7703415106497 782757789696 4752 68 256 100 271 k
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hlo hhi hr_big
    (kummer_D_ex_caseA 8 3 (by decide) (by decide))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)

private theorem pade_lyap_iv10 (k : Nat)
    (hlo : 13 * evIdx k ≤ 25 * gap k)
    (hhi : 20 * gap k ≤ 11 * evIdx k)
    (hbig : 2000000000 ≤ evIdx k) :
    13 * gap (k + 1) ≤ 6 * evIdx (k + 1) := by
  have hdk : 700000000 ≤ gap k := by omega
  have hr_big : 6000000 ≤ gap k / (2 * 8) := by omega
  exact pade_lyap_step 13 25 11 20 6 13 8 4 3 77 8 25
    1 1 1 55 180 87 195 k
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hlo hhi hr_big
    (kummer_D_ex_none 8 4 3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)

private theorem pade_lyap_iv11 (k : Nat)
    (hlo : 11 * evIdx k ≤ 20 * gap k)
    (hhi : 29 * gap k ≤ 17 * evIdx k)
    (hbig : 2000000000 ≤ evIdx k) :
    13 * gap (k + 1) ≤ 6 * evIdx (k + 1) := by
  have hdk : 700000000 ≤ gap k := by omega
  have hr_big : 6000000 ≤ gap k / (2 * 11) := by omega
  exact pade_lyap_step 11 20 17 29 6 13 11 5 4 97 9 25
    1 1 1 56 219 90 234 k
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hlo hhi hr_big
    (kummer_D_ex_none 11 5 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)


private def lyapW (k : Nat) : Nat :=
  if 13 * gap k ≤ 6 * evIdx k then 10000
  else if 11 * gap k ≤ 6 * evIdx k then 10538
  else if 20 * gap k ≤ 11 * evIdx k then 10569
  else if 9 * gap k ≤ 5 * evIdx k then 10607
  else if 16 * gap k ≤ 9 * evIdx k then 10660
  else 10820

private theorem lyapW_ge (k : Nat) : 10000 ≤ lyapW k := by
  unfold lyapW; split_ifs <;> omega

private theorem lyapW_le (k : Nat) : lyapW k ≤ 10820 := by
  unfold lyapW; split_ifs <;> omega

private theorem lyapW_le_of_6_13 (k : Nat) (h : 13 * gap k ≤ 6 * evIdx k) : lyapW k = 10000 := by
  unfold lyapW; rw [if_pos h]

private theorem lyapW_le_of_6_11 (k : Nat) (h : 11 * gap k ≤ 6 * evIdx k) : lyapW k ≤ 10538 := by
  unfold lyapW; split_ifs <;> omega

private theorem lyapW_le_of_11_20 (k : Nat) (h : 20 * gap k ≤ 11 * evIdx k) : lyapW k ≤ 10569 := by
  unfold lyapW; split_ifs <;> omega

private theorem lyapW_le_of_5_9 (k : Nat) (h : 9 * gap k ≤ 5 * evIdx k) : lyapW k ≤ 10607 := by
  unfold lyapW; split_ifs <;> omega

private theorem lyapW_le_of_9_16 (k : Nat) (h : 16 * gap k ≤ 9 * evIdx k) : lyapW k ≤ 10660 := by
  unfold lyapW; split_ifs <;> omega

private theorem lyap_step_22_15 (k : Nat) (hbig : 2000000000 ≤ evIdx k) :
    15 * (lyapW (k + 1) * evIdx (k + 1)) ≤ 22 * (lyapW k * evIdx k) := by
  have hupper : 29 * gap k ≤ 17 * evIdx k := by
    have he := evIdx_elementary_step k
    rw [evIdx_succ] at he
    omega
  have hnext : evIdx (k + 1) = evIdx k + gap k := evIdx_succ k
  by_cases c0 : 20 * gap k ≤ 7 * evIdx k
  · have hwk : 10000 ≤ lyapW k := lyapW_ge k
    have hwn : lyapW (k + 1) ≤ 10820 := lyapW_le (k + 1)
    have hmul : 15 * lyapW (k + 1) * evIdx (k + 1) ≤ 15 * 10820 * evIdx (k + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 15 hwn)
    have hmul2 : 22 * 10000 * evIdx k ≤ 22 * lyapW k * evIdx k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 22 hwk)
    have hlin : 15 * 10820 * (evIdx k + gap k) ≤ 22 * 10000 * evIdx k := by omega
    rw [hnext] at hmul ⊢; rw [← Nat.mul_assoc, ← Nat.mul_assoc]; exact le_trans hmul (le_trans hlin hmul2)
  · by_cases c1 : 8 * gap k ≤ 3 * evIdx k
    · have hwk : 10000 ≤ lyapW k := lyapW_ge k
      have hwn : lyapW (k + 1) ≤ 10660 :=
        lyapW_le_of_9_16 (k + 1) (pade_lyap_iv01 k (by omega) c1 hbig)
      have hmul : 15 * lyapW (k + 1) * evIdx (k + 1) ≤ 15 * 10660 * evIdx (k + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 15 hwn)
      have hmul2 : 22 * 10000 * evIdx k ≤ 22 * lyapW k * evIdx k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 22 hwk)
      have hlin : 15 * 10660 * (evIdx k + gap k) ≤ 22 * 10000 * evIdx k := by omega
      rw [hnext] at hmul ⊢; rw [← Nat.mul_assoc, ← Nat.mul_assoc]; exact le_trans hmul (le_trans hlin hmul2)
    · by_cases c2 : 34 * gap k ≤ 13 * evIdx k
      · have hwk : 10000 ≤ lyapW k := lyapW_ge k
        have hwn : lyapW (k + 1) ≤ 10607 :=
          lyapW_le_of_5_9 (k + 1) (pade_lyap_iv02 k (by omega) c2 hbig)
        have hmul : 15 * lyapW (k + 1) * evIdx (k + 1) ≤ 15 * 10607 * evIdx (k + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 15 hwn)
        have hmul2 : 22 * 10000 * evIdx k ≤ 22 * lyapW k * evIdx k :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 22 hwk)
        have hlin : 15 * 10607 * (evIdx k + gap k) ≤ 22 * 10000 * evIdx k := by omega
        rw [hnext] at hmul ⊢; rw [← Nat.mul_assoc, ← Nat.mul_assoc]; exact le_trans hmul (le_trans hlin hmul2)
      · by_cases c3 : 31 * gap k ≤ 12 * evIdx k
        · have hwk : 10000 ≤ lyapW k := lyapW_ge k
          have hwn : lyapW (k + 1) ≤ 10569 :=
            lyapW_le_of_11_20 (k + 1) (pade_lyap_iv03 k (by omega) c3 hbig)
          have hmul : 15 * lyapW (k + 1) * evIdx (k + 1) ≤ 15 * 10569 * evIdx (k + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 15 hwn)
          have hmul2 : 22 * 10000 * evIdx k ≤ 22 * lyapW k * evIdx k :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 22 hwk)
          have hlin : 15 * 10569 * (evIdx k + gap k) ≤ 22 * 10000 * evIdx k := by omega
          rw [hnext] at hmul ⊢; rw [← Nat.mul_assoc, ← Nat.mul_assoc]; exact le_trans hmul (le_trans hlin hmul2)
        · by_cases c4 : 23 * gap k ≤ 9 * evIdx k
          · have hwk : 10000 ≤ lyapW k := lyapW_ge k
            have hwn : lyapW (k + 1) ≤ 10538 :=
              lyapW_le_of_6_11 (k + 1) (pade_lyap_iv04 k (by omega) c4 hbig)
            have hmul : 15 * lyapW (k + 1) * evIdx (k + 1) ≤ 15 * 10538 * evIdx (k + 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 15 hwn)
            have hmul2 : 22 * 10000 * evIdx k ≤ 22 * lyapW k * evIdx k :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 22 hwk)
            have hlin : 15 * 10538 * (evIdx k + gap k) ≤ 22 * 10000 * evIdx k := by omega
            rw [hnext] at hmul ⊢; rw [← Nat.mul_assoc, ← Nat.mul_assoc]; exact le_trans hmul (le_trans hlin hmul2)
          · -- For all x in (9/23, 17/29], next step satisfies 13 * gap (k+1) <= 6 * evIdx (k+1), so lyapW (k+1) = 10000!
            have hnext_6_13 : 13 * gap (k + 1) ≤ 6 * evIdx (k + 1) := by
              by_cases d5 : 5 * gap k ≤ 2 * evIdx k
              · exact pade_lyap_iv05 k (by omega) d5 hbig
              · by_cases d6 : 7 * gap k ≤ 3 * evIdx k
                · exact pade_lyap_iv06 k (by omega) d6 hbig
                · by_cases d7 : 15 * gap k ≤ 7 * evIdx k
                  · exact pade_lyap_iv07 k (by omega) d7 hbig
                  · by_cases d8 : 2 * gap k ≤ 1 * evIdx k
                    · exact pade_lyap_iv08 k (by omega) d8 hbig
                    · by_cases d9 : 25 * gap k ≤ 13 * evIdx k
                      · exact pade_lyap_iv09 k (by omega) d9 hbig
                      · by_cases d10 : 20 * gap k ≤ 11 * evIdx k
                        · exact pade_lyap_iv10 k (by omega) d10 hbig
                        · exact pade_lyap_iv11 k (by omega) hupper hbig
            have hwn : lyapW (k + 1) = 10000 := lyapW_le_of_6_13 (k + 1) hnext_6_13
            rw [hwn, hnext]
            unfold lyapW
            split_ifs <;> omega

private theorem lyap_ind_22_15 (k : Nat) :
    15 ^ k * (lyapW k * evIdx k) ≤ 24000000000000 * 22 ^ k := by
  induction k with
  | zero =>
    have h0 : evIdx 0 = 0 := rfl
    rw [h0]; simp
  | succ k ih =>
    by_cases hbig : 2000000000 ≤ evIdx k
    · have hst := lyap_step_22_15 k hbig
      calc 15 ^ (k + 1) * (lyapW (k + 1) * evIdx (k + 1))
          = 15 ^ k * (15 * (lyapW (k + 1) * evIdx (k + 1))) := by rw [Nat.pow_succ]; ring
        _ ≤ 15 ^ k * (22 * (lyapW k * evIdx k)) := Nat.mul_le_mul_left _ hst
        _ = 22 * (15 ^ k * (lyapW k * evIdx k)) := by ring
        _ ≤ 22 * (24000000000000 * 22 ^ k) := Nat.mul_le_mul_left 22 ih
        _ = 24000000000000 * 22 ^ (k + 1) := by rw [Nat.pow_succ]; ring
    · have he := evIdx_elementary_step k
      have hnext_le : evIdx (k + 1) ≤ 3200000000 := by omega
      have hwn : lyapW (k + 1) ≤ 10820 := lyapW_le (k + 1)
      have h15_22 : 15 ^ k ≤ 22 ^ k := Nat.pow_le_pow_left (by decide) k
      have hconst : 15 * (10820 * 3200000000) ≤ 24000000000000 * 22 := by decide
      calc 15 ^ (k + 1) * (lyapW (k + 1) * evIdx (k + 1))
          = 15 ^ k * (15 * (lyapW (k + 1) * evIdx (k + 1))) := by rw [Nat.pow_succ]; ring
        _ ≤ 22 ^ k * (15 * (10820 * 3200000000)) :=
            Nat.mul_le_mul h15_22 (Nat.mul_le_mul_left 15 (Nat.mul_le_mul hwn hnext_le))
        _ ≤ 22 ^ k * (24000000000000 * 22) := Nat.mul_le_mul_left _ hconst
        _ = 24000000000000 * 22 ^ (k + 1) := by rw [Nat.pow_succ]; ring

private theorem evIdx_beats_22_15 (k : Nat) :
    15 ^ k * evIdx k ≤ 2400000000 * 22 ^ k := by
  have h1 := lyap_ind_22_15 k
  have hwk := lyapW_ge k
  have hmul : 10000 * (15 ^ k * evIdx k) ≤ 10000 * (2400000000 * 22 ^ k) := by
    calc 10000 * (15 ^ k * evIdx k)
        = 15 ^ k * (10000 * evIdx k) := by ring
      _ ≤ 15 ^ k * (lyapW k * evIdx k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hwk)
      _ ≤ 24000000000000 * 22 ^ k := h1
      _ = 10000 * (2400000000 * 22 ^ k) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by decide)

private theorem le_evIdx_evCountSeq (n : Nat) : n ≤ evIdx (evCountSeq n) := by
  obtain ⟨k, hlo, hhi⟩ := evIdx_locate n
  have h1 := (evIdx_even_and_between k).2.2
  by_cases hne : n = evIdx k
  · subst hne; rw [h1]
  · have hmid : ∀ m, evIdx k < m → m ≤ evIdx (k + 1) → evCountSeq m = k + 1 := by
      intro m hlt hle
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm : m = evIdx k
        · subst hm
          rw [evCountSeq, if_pos (evIdx_even_and_between k).1, h1]
        · have hprev := ih (by omega) (by omega)
          have hodd : aSeq m % 2 ≠ 0 := by
            have := (evIdx_even_and_between k).2.1 m (by omega) (by omega)
            omega
          rw [evCountSeq, if_neg hodd, hprev, Nat.add_zero]
    rw [hmid n (by omega) (by omega)]
    omega

private theorem list_sum_append_nat (l₁ l₂ : List Nat) :
    (l₁ ++ l₂).sum = l₁.sum + l₂.sum := by
  induction l₁ with
  | nil => simp only [List.nil_append, List.sum_nil, Nat.zero_add]
  | cons x xs ih =>
    simp only [List.cons_append, List.sum_cons, ih, Nat.add_assoc]

private theorem evCountSeq_eq_list_sum : ∀ n : Nat,
    evCountSeq n = ((List.range n).map (fun i => if aSeq i % 2 = 0 then 1 else 0)).sum
  | 0 => rfl
  | n + 1 => by
    rw [evCountSeq, evCountSeq_eq_list_sum n, List.range_succ, List.map_append,
        list_sum_append_nat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]



/-- **Public Theorem 4 (Breaking the Antihydra `22 / 15` Barrier)**:
For the Antihydra orbit (`a 0 = 8`, `a (n + 1) = (3 * a n) / 2`), the even-index count `E(n)`
satisfies `15 ^ E(n) * (n + 1) ≤ 4000000000 * 22 ^ E(n)` for every `n`, giving
`E(n) ≥ log_{22/15}(n) - O(1) ≈ 2.61142 * ln(n)` (+20.26% past `log_2(3)` and +5.88% past
`R3.H2.R1`'s `3 / 2` barrier). -/
theorem antihydra_beats_twenty_two_fifteenths_barrier
    (a : ℕ → ℕ) (a0 : a 0 = 8) (ha : ∀ n, a (n + 1) = (3 * a n) / 2) :
    ∀ n : ℕ,
      15 ^ ((List.range n).map (fun i => if a i % 2 = 0 then 1 else 0)).sum * (n + 1) ≤
        4000000000 * 22 ^ ((List.range n).map (fun i => if a i % 2 = 0 then 1 else 0)).sum := by
  have haeq : a = aSeq := funext (aSeq_unique a a0 ha)
  subst haeq
  intro n
  rw [← evCountSeq_eq_list_sum n]
  set k := evCountSeq n
  have hle : n ≤ evIdx k := le_evIdx_evCountSeq n
  have hb := evIdx_beats_22_15 k
  have h15_22 : 15 ^ k ≤ 22 ^ k := Nat.pow_le_pow_left (by decide) k
  calc 15 ^ k * (n + 1)
      = 15 ^ k * n + 15 ^ k := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ 15 ^ k * evIdx k + 22 ^ k := Nat.add_le_add (Nat.mul_le_mul_left _ hle) h15_22
    _ ≤ 2400000000 * 22 ^ k + 22 ^ k := Nat.add_le_add_right hb _
    _ ≤ 4000000000 * 22 ^ k := by omega


/- ### Section 9: Reduction of `R3.H2.R1.H2` (`100000 < k`) to `H1` (`100000 < k ≤ 200000`) and `H2` (`200000 < k`) -/

/-- Finite Syracuse odd-cofactor range (`100000 < k ≤ 200000`, extending verification to `N = 400719`). -/
def H1 : Prop :=
  ∀ (d u : ℕ → ℕ), d 0 = 1 → u 0 = 11 → (∀ k, 1 ≤ d k) → (∀ k, u k % 2 = 1) →
    (∀ k, 2 ^ (d (k + 1)) * u (k + 1) = 3 ^ (d k) * u k + 1) →
    ∀ k : ℕ, 100000 < k → k ≤ 200000 →
      ((List.range k).map d).sum + 5 ≤ 3 * k

/-- Asymptotic Syracuse odd-cofactor range (`200000 < k`). -/
def H2 : Prop :=
  ∀ (d u : ℕ → ℕ), d 0 = 1 → u 0 = 11 → (∀ k, 1 ≤ d k) → (∀ k, u k % 2 = 1) →
    (∀ k, 2 ^ (d (k + 1)) * u (k + 1) = 3 ^ (d k) * u k + 1) →
    ∀ k : ℕ, 200000 < k →
      ((List.range k).map d).sum + 5 ≤ 3 * k

theorem main : H1 → H2 → OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R3_H2_R1.H2 := by
  intro h1 h2 d u hd0 hu0 hd_pos hu_odd hsyr k hk
  by_cases hkle : k ≤ 200000
  · exact h1 d u hd0 hu0 hd_pos hu_odd hsyr k hk hkle
  · exact h2 d u hd0 hu0 hd_pos hu_odd hsyr k (by omega)

end OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R3_H2_R1_H2_R1
