import FormalConjectures.Other.BeaverMathOlympiad

/-
# Antihydra (BMO#2): Zero-Inflation 4-Bit Convex Mahler Reduction (`R3`) and Analytic Frontier Theorems

This reduction splits `BeaverMathOlympiad.beaver_math_olympiad_problem_2_antihydra` using the exact
4-bit convex Mahler weight `W_3(i) = 9 e_i + 6 e_{i+1} + 4 e_{i+2} + 8 e_{i+3}` (total weight
`27 = 3^3`, exact asymptotic threshold `1/3`, zero density inflation). Because `R_3(0) = 19 >= R_3(N)`
for every `N`, the inequality `9 * N <= sum_{i < N} W_3(i)` directly implies `b N >= 0` for all `N`.

In addition to `H1`, `H2`, and `main`, this file proves three self-contained public theorems:
1. `antihydra_beats_log2_3_barrier`: via the Catalan-pair (`3^2 - 2^3 = 1`) 2-adic Pade method,
   `7 ^ E(n) * (n + 1) <= 200000 * 11 ^ E(n)` for all `n`, giving `E(n) >= 2.21246 * ln(n) - O(1)`
   and strictly breaking the elementary positivity ceiling `1 / ln(log_2 3) = 2.17127 * ln(n)`.
2. `antihydra_implies_mahler_barrier_805_1539`: proving Antihydra strictly implies
   `limsup r_n >= 805 / 1539 > 1 / 2` (beating Mahler's Z-number threshold).
3. `antihydra_from_mahler_exact_M3`: zero-inflation 4-bit convex Mahler reduction directly to
   `∀ n, b n ≥ 0`.
-/

namespace OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R3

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

/-- One-line binomial-theorem upper bound on `|P(2r+1, r+t, r, -8)|` (`t ≤ 1`):
`|P| * 15^r ≤ 16 * (r + 2) * 512^r`. -/
private theorem bound_P_sym (r t : Nat) (ht : t ≤ 1) :
    (padeP (2 * r + 1) (r + t) r (-8)).natAbs * 15 ^ r ≤ 16 * (r + 2) * 512 ^ r := by
  unfold padeP
  have hterm : ∀ j, j < r + t + 1 →
      ((((padeBinom (2 * r + 1 - r - 1 + j) j * padeBinom (r + t + r - j) r : Nat) : Int) * (-8 : Int) ^ j).natAbs) * 15 ^ r ≤
      16 * 512 ^ r := by
    intro j hj
    have ha : 2 * r + 1 - r - 1 + j = r + j := by omega
    have hb : r + t + r - j = 2 * r + t - j := by omega
    rw [ha, hb, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]
    have h8 : ((-8 : Int).natAbs) = 8 := rfl
    rw [h8]
    have h1 : padeBinom (r + j) j = padeBinom (r + j) r := by
      have := padeBinom_symm (r + j) j (by omega)
      have hsub : r + j - j = r := by omega
      rw [hsub] at this; exact this.symm
    have h2 : padeBinom (2 * r + t - j) r = padeBinom (2 * r + t - j) (r + t - j) := by
      have := padeBinom_symm (2 * r + t - j) r (by omega)
      have hsub : 2 * r + t - j - r = r + t - j := by omega
      rw [hsub] at this; exact this.symm
    have hb1 : padeBinom (r + j) r ≤ 2 ^ (r + j) := by
      have := padeBinom_term_le (r + j) r 1 1 (by omega)
      simpa using this
    have hb2 : padeBinom (2 * r + t - j) (r + t - j) * 15 ^ r ≤ 16 ^ (2 * r + t - j) := by
      have := padeBinom_term_le (2 * r + t - j) (r + t - j) 1 15 (by omega)
      have hsub : 2 * r + t - j - (r + t - j) = r := by omega
      rw [hsub, Nat.one_pow, Nat.mul_one] at this
      exact this
    have hmul : padeBinom (r + j) r * (padeBinom (2 * r + t - j) (r + t - j) * 15 ^ r) * 8 ^ j ≤
        2 ^ (r + j) * 16 ^ (2 * r + t - j) * 8 ^ j :=
      Nat.mul_le_mul_right (8 ^ j) (Nat.mul_le_mul hb1 hb2)
    have hlhs : padeBinom (r + j) j * padeBinom (2 * r + t - j) r * 8 ^ j * 15 ^ r =
        padeBinom (r + j) r * (padeBinom (2 * r + t - j) (r + t - j) * 15 ^ r) * 8 ^ j := by
      rw [h1, h2]; ac_rfl
    rw [hlhs]
    have hrhs : 2 ^ (r + j) * 16 ^ (2 * r + t - j) * 8 ^ j = 16 ^ t * 512 ^ r := by
      have h16 : (16 : Nat) = 2 ^ 4 := rfl
      have h8p : (8 : Nat) = 2 ^ 3 := rfl
      have h512 : (512 : Nat) = 2 ^ 9 := rfl
      rw [h16, h8p, h512, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
        ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
      congr 1; omega
    have ht16 : 16 ^ t ≤ 16 := by
      cases t with
      | zero => decide
      | succ t' =>
        have : t' = 0 := by omega
        subst this; decide
    calc padeBinom (r + j) r * (padeBinom (2 * r + t - j) (r + t - j) * 15 ^ r) * 8 ^ j
        ≤ 2 ^ (r + j) * 16 ^ (2 * r + t - j) * 8 ^ j := hmul
      _ = 16 ^ t * 512 ^ r := hrhs
      _ ≤ 16 * 512 ^ r := Nat.mul_le_mul_right _ ht16
  have hmul_sum : (sumRange (r + t + 1) (fun j => ((padeBinom (2 * r + 1 - r - 1 + j) j * padeBinom (r + t + r - j) r : Nat) : Int) * (-8 : Int) ^ j)).natAbs * 15 ^ r =
      (sumRange (r + t + 1) (fun j => (((padeBinom (2 * r + 1 - r - 1 + j) j * padeBinom (r + t + r - j) r : Nat) : Int) * (-8 : Int) ^ j) * ((15 ^ r : Nat) : Int))).natAbs := by
    rw [sumRange_mul_right, Int.natAbs_mul, Int.natAbs_natCast]
  rw [hmul_sum]
  have hsum := sumRange_natAbs_le (r + t + 1)
    (fun j => (((padeBinom (2 * r + 1 - r - 1 + j) j * padeBinom (r + t + r - j) r : Nat) : Int) * (-8 : Int) ^ j) * ((15 ^ r : Nat) : Int))
    (16 * 512 ^ r)
    (fun j hj => by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact hterm j hj)
  have hlen : r + t + 1 ≤ r + 2 := by omega
  calc _ ≤ (r + t + 1) * (16 * 512 ^ r) := hsum
    _ ≤ (r + 2) * (16 * 512 ^ r) := Nat.mul_le_mul_right _ hlen
    _ = 16 * (r + 2) * 512 ^ r := by ac_rfl

/-- One-line binomial-theorem upper bound on `|Q(2r+1, r+t, r, -8)|` (`t ≤ 1`):
`5 * |Q| * 15^r ≤ 12 * (r + 1) * 864^r`. -/
private theorem bound_Q_sym (r t : Nat) (ht : t ≤ 1) :
    5 * (padeQ (2 * r + 1) (r + t) r (-8)).natAbs * 15 ^ r ≤ 12 * (r + 1) * 864 ^ r := by
  unfold padeQ
  have hterm : ∀ k, k < r + 1 →
      5 * ((-1 : Int) ^ k * ((padeBinom (2 * r + 1 + (r + t)) k * padeBinom (r + t + r - k) (r + t) : Nat) : Int) * (-8 : Int) ^ k).natAbs * 15 ^ r ≤
      12 * 864 ^ r := by
    intro k hk
    have ha : 2 * r + 1 + (r + t) = 3 * r + 1 + t := by omega
    have hb : r + t + r - k = 2 * r + t - k := by omega
    rw [ha, hb, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast]
    have h1 : ((-1 : Int).natAbs) = 1 := rfl
    have h8 : ((-8 : Int).natAbs) = 8 := rfl
    rw [h1, h8, Nat.one_pow, Nat.one_mul]
    have hb1 : padeBinom (3 * r + 1 + t) k * 2 ^ (3 * r + 1 + t - k) ≤ 3 ^ (3 * r + 1 + t) := by
      have := padeBinom_term_le (3 * r + 1 + t) k 1 2 (by omega)
      rw [Nat.one_pow, Nat.mul_one] at this
      exact this
    have hsym : padeBinom (2 * r + t - k) (r + t) = padeBinom (2 * r + t - k) (r - k) := by
      have := padeBinom_symm (2 * r + t - k) (r + t) (by omega)
      have hsub : 2 * r + t - k - (r + t) = r - k := by omega
      rw [hsub] at this; exact this.symm
    have hb2 : padeBinom (2 * r + t - k) (r + t) * 15 ^ (r + t) ≤ 16 ^ (2 * r + t - k) := by
      rw [hsym]
      have := padeBinom_term_le (2 * r + t - k) (r - k) 1 15 (by omega)
      have hsub : 2 * r + t - k - (r - k) = r + t := by omega
      rw [hsub, Nat.one_pow, Nat.mul_one] at this
      exact this
    have hmul : padeBinom (3 * r + 1 + t) k * 2 ^ (3 * r + 1 + t - k) * (padeBinom (2 * r + t - k) (r + t) * 15 ^ (r + t)) * 16 ^ k ≤
        3 ^ (3 * r + 1 + t) * 16 ^ (2 * r + t - k) * 16 ^ k :=
      Nat.mul_le_mul_right (16 ^ k) (Nat.mul_le_mul hb1 hb2)
    have hpowL : 2 ^ (3 * r + 1 + t - k) * 16 ^ k = 2 ^ (3 * r + 1 + t) * 8 ^ k := by
      have h16 : (16 : Nat) = 2 ^ 4 := rfl
      have h8p : (8 : Nat) = 2 ^ 3 := rfl
      rw [h16, h8p, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
      congr 1; omega
    have hpowR : 16 ^ (2 * r + t - k) * 16 ^ k = 16 ^ (2 * r + t) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hcoeff : 5 * (3 ^ (1 + t) * 16 ^ t) ≤ 12 * (2 ^ (1 + t) * 15 ^ t) := by
      cases t with
      | zero => decide
      | succ t' =>
        have : t' = 0 := by omega
        subst this; decide
    have hD_pos : 0 < 2 ^ (3 * r + 1 + t) * 15 ^ t :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    have hscaled : (5 * (padeBinom (3 * r + 1 + t) k * padeBinom (2 * r + t - k) (r + t)) * 8 ^ k * 15 ^ r) *
        (2 ^ (3 * r + 1 + t) * 15 ^ t) ≤
        (12 * 864 ^ r) * (2 ^ (3 * r + 1 + t) * 15 ^ t) := by
      have hL : (5 * (padeBinom (3 * r + 1 + t) k * padeBinom (2 * r + t - k) (r + t)) * 8 ^ k * 15 ^ r) *
          (2 ^ (3 * r + 1 + t) * 15 ^ t) =
          5 * (padeBinom (3 * r + 1 + t) k * 2 ^ (3 * r + 1 + t - k) *
            (padeBinom (2 * r + t - k) (r + t) * 15 ^ (r + t)) * 16 ^ k) := by
        rw [Nat.pow_add 15 r t]
        calc (5 * (padeBinom (3 * r + 1 + t) k * padeBinom (2 * r + t - k) (r + t)) * 8 ^ k * 15 ^ r) * (2 ^ (3 * r + 1 + t) * 15 ^ t)
            = 5 * (padeBinom (3 * r + 1 + t) k * padeBinom (2 * r + t - k) (r + t) * (15 ^ r * 15 ^ t) * (2 ^ (3 * r + 1 + t) * 8 ^ k)) := by ac_rfl
          _ = 5 * (padeBinom (3 * r + 1 + t) k * padeBinom (2 * r + t - k) (r + t) * (15 ^ r * 15 ^ t) * (2 ^ (3 * r + 1 + t - k) * 16 ^ k)) := by rw [← hpowL]
          _ = _ := by ring
      have hR1 : 5 * (3 ^ (3 * r + 1 + t) * 16 ^ (2 * r + t - k) * 16 ^ k) =
          (5 * (3 ^ (1 + t) * 16 ^ t)) * 6912 ^ r := by
        rw [Nat.mul_assoc (3 ^ (3 * r + 1 + t)), hpowR]
        rw [show 3 * r + 1 + t = 3 * r + (1 + t) by omega, Nat.pow_add 3, Nat.pow_add 16,
          Nat.pow_mul 3 3 r, Nat.pow_mul 16 2 r]
        have h6912 : (3 ^ 3) ^ r * (16 ^ 2) ^ r = 6912 ^ r := by rw [← Nat.mul_pow]; norm_num
        calc 5 * ((3 ^ 3) ^ r * 3 ^ (1 + t) * ((16 ^ 2) ^ r * 16 ^ t))
            = (5 * (3 ^ (1 + t) * 16 ^ t)) * ((3 ^ 3) ^ r * (16 ^ 2) ^ r) := by ring
          _ = _ := by rw [h6912]
      have hR2 : (12 * 864 ^ r) * (2 ^ (3 * r + 1 + t) * 15 ^ t) =
          (12 * (2 ^ (1 + t) * 15 ^ t)) * 6912 ^ r := by
        rw [show 3 * r + 1 + t = 3 * r + (1 + t) by omega, Nat.pow_add 2, Nat.pow_mul 2 3 r]
        have h6912 : 864 ^ r * (2 ^ 3) ^ r = 6912 ^ r := by rw [← Nat.mul_pow]; norm_num
        calc (12 * 864 ^ r) * ((2 ^ 3) ^ r * 2 ^ (1 + t) * 15 ^ t)
            = (12 * (2 ^ (1 + t) * 15 ^ t)) * (864 ^ r * (2 ^ 3) ^ r) := by ac_rfl
          _ = _ := by rw [h6912]
      rw [hL, hR2]
      calc 5 * (padeBinom (3 * r + 1 + t) k * 2 ^ (3 * r + 1 + t - k) * (padeBinom (2 * r + t - k) (r + t) * 15 ^ (r + t)) * 16 ^ k)
          ≤ 5 * (3 ^ (3 * r + 1 + t) * 16 ^ (2 * r + t - k) * 16 ^ k) := Nat.mul_le_mul_left 5 hmul
        _ = (5 * (3 ^ (1 + t) * 16 ^ t)) * 6912 ^ r := hR1
        _ ≤ (12 * (2 ^ (1 + t) * 15 ^ t)) * 6912 ^ r := Nat.mul_le_mul_right _ hcoeff
    rw [← Nat.mul_assoc 5]
    exact Nat.le_of_mul_le_mul_right hscaled hD_pos
  have hmul_sum : 5 * (sumRange (r + 1) (fun k => (-1 : Int) ^ k * ((padeBinom (2 * r + 1 + (r + t)) k * padeBinom (r + t + r - k) (r + t) : Nat) : Int) * (-8 : Int) ^ k)).natAbs * 15 ^ r =
      (sumRange (r + 1) (fun k => (((5 : Nat) : Int) * ((-1 : Int) ^ k * ((padeBinom (2 * r + 1 + (r + t)) k * padeBinom (r + t + r - k) (r + t) : Nat) : Int) * (-8 : Int) ^ k)) * ((15 ^ r : Nat) : Int))).natAbs := by
    rw [sumRange_mul_right, sumRange_mul_left, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  rw [hmul_sum]
  have hsum := sumRange_natAbs_le (r + 1)
    (fun k => (((5 : Nat) : Int) * ((-1 : Int) ^ k * ((padeBinom (2 * r + 1 + (r + t)) k * padeBinom (r + t + r - k) (r + t) : Nat) : Int) * (-8 : Int) ^ k)) * ((15 ^ r : Nat) : Int))
    (12 * 864 ^ r)
    (fun k hk => by
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
      exact hterm k hk)
  calc _ ≤ (r + 1) * (12 * 864 ^ r) := hsum
    _ = 12 * (r + 1) * 864 ^ r := by ac_rfl

/-- **Catalan-Pair 2-adic Diophantine Bound**:
For any `r`, `δ ≤ 3`, `u`, `d2 : Nat` such that `2^d2 ∣ (3^(4r + 2 + δ) * u + 1)`,
`5 * 15^r * 2^(min d2 (6r + 3)) ≤ 80 * (r + 2) * 512^r + 324 * (r + 1) * u * 864^r`. -/
private theorem catalan_2adic_bound (r δ u d2 : Nat) (hδ : δ ≤ 3)
    (hdiv : 2 ^ d2 ∣ 3 ^ (4 * r + 2 + δ) * u + 1) :
    5 * 15 ^ r * 2 ^ (min d2 (6 * r + 3)) ≤
    80 * (r + 2) * 512 ^ r + 324 * (r + 1) * u * 864 ^ r := by
  have hq : r < 2 * r + 1 := by omega
  have hnz := pade_linear_form_nonzero (2 * r + 1) r r hq (-8) 1 ((3 ^ δ * u : Nat) : Int)
    (by decide) (by decide)
  have hex : ∃ t : Nat, t ≤ 1 ∧
      padeP (2 * r + 1) (r + t) r (-8) + ((3 ^ δ * u : Nat) : Int) * padeQ (2 * r + 1) (r + t) r (-8) ≠ 0 := by
    rcases hnz with h0 | h1
    · exact ⟨0, by omega, by simpa using h0⟩
    · exact ⟨1, by omega, by simpa using h1⟩
  obtain ⟨t, ht, hDne⟩ := hex
  let P := padeP (2 * r + 1) (r + t) r (-8)
  let Q := padeQ (2 * r + 1) (r + t) r (-8)
  let D := P + ((3 ^ δ * u : Nat) : Int) * Q
  let M := min d2 (6 * r + 3)
  obtain ⟨v, hv⟩ := hdiv
  have h3pow : ((3 ^ (4 * r + 2 + δ) * u + 1 : Nat) : Int) =
      ((3 ^ δ * u : Nat) : Int) * (9 : Int) ^ (2 * r + 1) + 1 := by
    have hnat : 3 ^ (4 * r + 2 + δ) * u + 1 = (3 ^ δ * u) * 9 ^ (2 * r + 1) + 1 := by
      have h9 : 9 ^ (2 * r + 1) = 3 ^ (4 * r + 2) := by
        rw [show (9 : Nat) = 3 ^ 2 by decide, ← Nat.pow_mul]; congr 1; omega
      rw [h9, Nat.pow_add]; ac_rfl
    rw [hnat]; grind
  have hD_eq : D = P * ((2 ^ d2 * v : Nat) : Int) -
      ((3 ^ δ * u : Nat) : Int) * (P * (9 : Int) ^ (2 * r + 1) - Q) := by
    have hvI : ((2 ^ d2 * v : Nat) : Int) = ((3 ^ δ * u : Nat) : Int) * (9 : Int) ^ (2 * r + 1) + 1 := by
      rw [← hv, h3pow]
    dsimp [D]
    dsimp at hvI
    rw [hvI, Int.mul_add, Int.mul_one, Int.mul_sub]
    have hcomm : P * ((3 : Int) ^ δ * (u : Int) * (9 : Int) ^ (2 * r + 1)) =
        (3 : Int) ^ δ * (u : Int) * (P * (9 : Int) ^ (2 * r + 1)) := by
      rw [← Int.mul_assoc, Int.mul_comm P, Int.mul_assoc]
    rw [hcomm]; omega
  have hdiv1 : ((2 : Int) ^ M) ∣ (P * ((2 ^ d2 * v : Nat) : Int)) := by
    have hMd2 : M ≤ d2 := Nat.min_le_left _ _
    have hpow : ((2 ^ d2 : Nat) : Int) = (2 : Int) ^ M * (2 : Int) ^ (d2 - M) := by
      have hd : d2 = M + (d2 - M) := by omega
      have hnat : 2 ^ d2 = 2 ^ M * 2 ^ (d2 - M) := by
        calc 2 ^ d2 = 2 ^ (M + (d2 - M)) := by rw [← hd]
          _ = 2 ^ M * 2 ^ (d2 - M) := Nat.pow_add _ _ _
      rw [hnat]; grind
    refine ⟨P * ((2 : Int) ^ (d2 - M) * (v : Int)), ?_⟩
    rw [Int.natCast_mul, hpow]; grind
  have hdiv2 : ((2 : Int) ^ M) ∣ (((3 ^ δ * u : Nat) : Int) * (P * (9 : Int) ^ (2 * r + 1) - Q)) := by
    obtain ⟨w, hw⟩ := catalan_2adic_divisibility (2 * r + 1) (r + t) r hq
    have hMle : M ≤ 3 * (r + t + r + 1) := by
      have : M ≤ 6 * r + 3 := Nat.min_le_right _ _
      omega
    have hpow : (2 : Int) ^ (3 * (r + t + r + 1)) = (2 : Int) ^ M * (2 : Int) ^ (3 * (r + t + r + 1) - M) := by
      have hd : 3 * (r + t + r + 1) = M + (3 * (r + t + r + 1) - M) := by omega
      calc (2 : Int) ^ (3 * (r + t + r + 1)) = (2 : Int) ^ (M + (3 * (r + t + r + 1) - M)) := by rw [← hd]
        _ = (2 : Int) ^ M * (2 : Int) ^ (3 * (r + t + r + 1) - M) := Int.pow_add _ _ _
    refine ⟨((3 ^ δ * u : Nat) : Int) * ((2 : Int) ^ (3 * (r + t + r + 1) - M) * w), ?_⟩
    change ((3 ^ δ * u : Nat) : Int) * (padeP (2 * r + 1) (r + t) r (-8) * (9 : Int) ^ (2 * r + 1) - padeQ (2 * r + 1) (r + t) r (-8)) = _
    rw [hw, hpow]; grind
  have hdivD : ((2 : Int) ^ M) ∣ D := by
    rw [hD_eq]; exact Int.dvd_sub hdiv1 hdiv2
  obtain ⟨qD, hqD⟩ := hdivD
  have h2M_le : 2 ^ M ≤ D.natAbs := by
    have hqne : qD ≠ 0 := by
      intro h0; rw [h0, Int.mul_zero] at hqD; exact hDne hqD
    have hqpos : 1 ≤ qD.natAbs := by
      have := Int.natAbs_pos.mpr hqne; omega
    have habs : D.natAbs = 2 ^ M * qD.natAbs := by
      rw [hqD, Int.natAbs_mul, Int.natAbs_pow]; rfl
    calc 2 ^ M = 2 ^ M * 1 := (Nat.mul_one _).symm
      _ ≤ 2 ^ M * qD.natAbs := Nat.mul_le_mul_left _ hqpos
      _ = D.natAbs := habs.symm
  have htri : D.natAbs ≤ P.natAbs + 27 * u * Q.natAbs := by
    have h1 := Int.natAbs_add_le P (((3 ^ δ * u : Nat) : Int) * Q)
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
    have h3d : 3 ^ δ ≤ 27 := Nat.pow_le_pow_right (by decide) hδ
    have h2 : 3 ^ δ * u * Q.natAbs ≤ 27 * u * Q.natAbs :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3d)
    omega
  have hP := bound_P_sym r t ht
  have hQ := bound_Q_sym r t ht
  calc 5 * 15 ^ r * 2 ^ M
      ≤ 5 * 15 ^ r * D.natAbs := Nat.mul_le_mul_left _ h2M_le
    _ ≤ 5 * 15 ^ r * (P.natAbs + 27 * u * Q.natAbs) := Nat.mul_le_mul_left _ htri
    _ = 5 * (P.natAbs * 15 ^ r) + 27 * u * (5 * Q.natAbs * 15 ^ r) := by
        rw [Nat.mul_add]; congr 1 <;> ac_rfl
    _ ≤ 5 * (16 * (r + 2) * 512 ^ r) + 27 * u * (12 * (r + 1) * 864 ^ r) :=
        Nat.add_le_add (Nat.mul_le_mul_left 5 hP) (Nat.mul_le_mul_left (27 * u) hQ)
    _ = 80 * (r + 2) * 512 ^ r + 324 * (r + 1) * u * 864 ^ r := by grind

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

/-- Elementary growth lemma: `r + 2 ≤ 2 ^ (r / 100)` for all `r ≥ 1100`. -/
private theorem linear_le_pow2_div100 (r : Nat) (hr : 1100 ≤ r) :
    r + 2 ≤ 2 ^ (r / 100) := by
  have hq : 11 ≤ r / 100 := by omega
  have hbase : ∀ q, 11 ≤ q → 100 * (q + 1) + 2 ≤ 2 ^ q := by
    intro q hq
    induction q with
    | zero => omega
    | succ q ih =>
      by_cases hq11 : q < 11
      · have : q = 10 := by omega
        subst this; decide
      · have ih' := ih (by omega)
        rw [Nat.pow_succ]
        omega
  have h1 := hbase (r / 100) hq
  omega

/-- Exponential absorption lemma: for all `r ≥ 3600`,
`(1701 * (r + 2)) ^ 25 * 19683 ^ (25 * r) < 320 ^ (25 * r) * 2 ^ (149 * r)`. -/
private theorem pade_poly_absorption (r : Nat) (hr : 3600 ≤ r) :
    (1701 * (r + 2)) ^ 25 * 19683 ^ (25 * r) < 320 ^ (25 * r) * 2 ^ (149 * r) := by
  have hlin := linear_le_pow2_div100 r (by omega)
  have h1701 : 1701 < 2 ^ 11 := by decide
  have hstep1 : (1701 * (r + 2)) ^ 25 < 2 ^ (r / 3) := by
    have hprod : 1701 * (r + 2) < 2 ^ 11 * 2 ^ (r / 100) :=
      Nat.mul_lt_mul_of_lt_of_le h1701 hlin (by omega)
    rw [← Nat.pow_add] at hprod
    have hpow25 : (1701 * (r + 2)) ^ 25 < (2 ^ (11 + r / 100)) ^ 25 :=
      Nat.pow_lt_pow_left hprod (by decide)
    rw [← Nat.pow_mul] at hpow25
    have hexp : (11 + r / 100) * 25 ≤ r / 3 := by omega
    exact Nat.lt_of_lt_of_le hpow25 (Nat.pow_le_pow_right (by decide) hexp)
  have hstep2 : 2 ^ (r / 3) * 3 ^ r ≤ 4 ^ r := by
    have h54 : 2 * 3 ^ 3 ≤ 4 ^ 3 := by decide
    have hq : (2 * 3 ^ 3) ^ (r / 3) ≤ (4 ^ 3) ^ (r / 3) := Nat.pow_le_pow_left h54 _
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hq
    have hrem : 3 ^ (r % 3) ≤ 4 ^ (r % 3) := Nat.pow_le_pow_left (by decide) _
    have hsplit : 3 * (r / 3) + r % 3 = r := Nat.div_add_mod r 3
    have h3sp : 3 ^ r = 3 ^ (3 * (r / 3)) * 3 ^ (r % 3) := by
      calc 3 ^ r = 3 ^ (3 * (r / 3) + r % 3) := by rw [hsplit]
        _ = 3 ^ (3 * (r / 3)) * 3 ^ (r % 3) := Nat.pow_add _ _ _
    calc 2 ^ (r / 3) * 3 ^ r
        = (2 ^ (r / 3) * 3 ^ (3 * (r / 3))) * 3 ^ (r % 3) := by rw [h3sp]; ring
      _ ≤ 4 ^ (3 * (r / 3)) * 4 ^ (r % 3) := Nat.mul_le_mul hq hrem
      _ = 4 ^ r := by rw [← Nat.pow_add, hsplit]
  have hkey : 4 * 19683 ^ 25 ≤ 3 * (320 ^ 25 * 2 ^ 149) := by
    have h5 : 50 * 19683 ^ 5 ≤ 41 * 20480 ^ 5 := by decide
    have h25 := Nat.pow_le_pow_left h5 5
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h25
    have hsmall : 8 * 41 ^ 5 ≤ 3 * 50 ^ 5 := by decide
    have h20480 : 20480 ^ 25 = 2 * (320 ^ 25 * 2 ^ 149) := by
      have hfact : 20480 = 320 * 2 ^ 6 := by decide
      rw [hfact, Nat.mul_pow, ← Nat.pow_mul, show 6 * 25 = 1 + 149 by decide, Nat.pow_add, Nat.pow_one]
      ring
    have hstep : 50 ^ 5 * (8 * 19683 ^ 25) ≤ 50 ^ 5 * (3 * 20480 ^ 25) := by
      calc 50 ^ 5 * (8 * 19683 ^ 25)
          = 8 * (50 ^ 5 * 19683 ^ 25) := by rw [Nat.mul_left_comm]
        _ ≤ 8 * (41 ^ 5 * 20480 ^ 25) := Nat.mul_le_mul_left 8 h25
        _ = (8 * 41 ^ 5) * 20480 ^ 25 := by rw [← Nat.mul_assoc]
        _ ≤ (3 * 50 ^ 5) * 20480 ^ 25 := Nat.mul_le_mul_right _ hsmall
        _ = 50 ^ 5 * (3 * 20480 ^ 25) := by rw [Nat.mul_assoc, Nat.mul_left_comm 3]
    have h8le : 8 * 19683 ^ 25 ≤ 3 * 20480 ^ 25 :=
      Nat.le_of_mul_le_mul_left hstep (by decide)
    rw [h20480] at h8le
    have h2eq : 2 * (4 * 19683 ^ 25) ≤ 2 * (3 * (320 ^ 25 * 2 ^ 149)) := by
      calc 2 * (4 * 19683 ^ 25) = 8 * 19683 ^ 25 := by rw [← Nat.mul_assoc]
        _ ≤ 3 * (2 * (320 ^ 25 * 2 ^ 149)) := h8le
        _ = 2 * (3 * (320 ^ 25 * 2 ^ 149)) := by rw [Nat.mul_left_comm]
    exact Nat.le_of_mul_le_mul_left h2eq (by decide)
  have hkey_r : (4 * 19683 ^ 25) ^ r ≤ (3 * (320 ^ 25 * 2 ^ 149)) ^ r :=
    Nat.pow_le_pow_left hkey r
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hkey_r
  have h3r_pos : 0 < 3 ^ r := Nat.pow_pos (by decide)
  have hcomb : ((1701 * (r + 2)) ^ 25 * 19683 ^ (25 * r)) * 3 ^ r <
      (320 ^ (25 * r) * 2 ^ (149 * r)) * 3 ^ r := by
    calc ((1701 * (r + 2)) ^ 25 * 19683 ^ (25 * r)) * 3 ^ r
        = (1701 * (r + 2)) ^ 25 * (3 ^ r * 19683 ^ (25 * r)) := by
            rw [Nat.mul_assoc, Nat.mul_comm (19683 ^ (25 * r)) (3 ^ r)]
      _ < 2 ^ (r / 3) * (3 ^ r * 19683 ^ (25 * r)) :=
          Nat.mul_lt_mul_of_pos_right hstep1 (Nat.mul_pos h3r_pos (Nat.pow_pos (by decide)))
      _ = (2 ^ (r / 3) * 3 ^ r) * 19683 ^ (25 * r) := by rw [← Nat.mul_assoc]
      _ ≤ 4 ^ r * 19683 ^ (25 * r) := Nat.mul_le_mul_right _ hstep2
      _ ≤ 3 ^ r * (320 ^ (25 * r) * 2 ^ (149 * r)) := hkey_r
      _ = (320 ^ (25 * r) * 2 ^ (149 * r)) * 3 ^ r := Nat.mul_comm _ _
  exact Nat.lt_of_mul_lt_mul_right hcomb

private theorem lin_1701 (x : Nat) :
    80 * (x + 2) + 8424 * (x + 1) ≤ 5 * (1701 * (x + 2)) := by omega

/-- **Main Consecutive-Gap Exclusion Theorem (Catalan-Pair 2-adic Padé)**:
For every `k` with `evIdx k ≥ 26000`, EITHER `7 * evIdx (k + 1) ≤ 11 * evIdx k`
OR `49 * evIdx (k + 2) ≤ 121 * evIdx k`. -/
private theorem consecutive_gap_step (k : Nat) (hk : 26000 ≤ evIdx k) :
    7 * evIdx (k + 1) ≤ 11 * evIdx k ∨ 49 * evIdx (k + 2) ≤ 121 * evIdx k := by
  by_cases h1 : 7 * evIdx (k + 1) ≤ 11 * evIdx k
  · exact Or.inl h1
  · right
    have hgap_ge : 14858 ≤ gap k := by
      have : evIdx (k + 1) = evIdx k + gap k := evIdx_succ k
      omega
    let r := (gap k - 2) / 4
    let δ := (gap k - 2) % 4
    have hδ : δ ≤ 3 := by dsimp [δ]; omega
    have hr : 3600 ≤ r := by dsimp [r]; omega
    have hgap_eq : gap k = 4 * r + 2 + δ := by dsimp [r, δ]; omega
    have hnk_le : evIdx k ≤ 7 * r + 8 := by
      have : evIdx (k + 1) = evIdx k + gap k := evIdx_succ k
      omega
    have hu_bound : cof k * 2048 ^ r < 26 * 2187 ^ r := by
      have hht := syracuse_height_lt k
      have h7 := Nat.pow_lt_pow_left hht (by decide : 7 ≠ 0)
      have h11 : 11 * evIdx k ≤ 7 * evIdx (k + 1) := by omega
      have h2_11 : 2 ^ (11 * evIdx k) * (cof k) ^ 7 < 24 ^ 7 * 3 ^ (7 * evIdx k) := by
        have hL : 2 ^ (11 * evIdx k) * (cof k) ^ 7 ≤ (2 ^ evIdx (k + 1) * cof k) ^ 7 := by
          rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (evIdx (k + 1)) 7]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h11)
        have hR : (24 * 3 ^ evIdx k) ^ 7 = 24 ^ 7 * 3 ^ (7 * evIdx k) := by
          rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (evIdx k) 7]
        omega
      have h2048 : 2 ^ (11 * evIdx k) = 2048 ^ evIdx k := by rw [Nat.pow_mul]
      have h2187 : 3 ^ (7 * evIdx k) = 2187 ^ evIdx k := by rw [Nat.pow_mul]
      rw [h2048, h2187] at h2_11
      have hdiff_le : 2048 ^ (7 * r + 8 - evIdx k) ≤ 2187 ^ (7 * r + 8 - evIdx k) :=
        Nat.pow_le_pow_left (by decide) _
      have hpow_add : evIdx k + (7 * r + 8 - evIdx k) = 7 * r + 8 := by omega
      have h2048_sp : 2048 ^ (7 * r + 8) = 2048 ^ evIdx k * 2048 ^ (7 * r + 8 - evIdx k) := by
        calc 2048 ^ (7 * r + 8) = 2048 ^ (evIdx k + (7 * r + 8 - evIdx k)) := by rw [hpow_add]
          _ = 2048 ^ evIdx k * 2048 ^ (7 * r + 8 - evIdx k) := Nat.pow_add _ _ _
      have h7r8 : 2048 ^ (7 * r + 8) * (cof k) ^ 7 < 24 ^ 7 * 2187 ^ (7 * r + 8) := by
        calc 2048 ^ (7 * r + 8) * (cof k) ^ 7
            = (2048 ^ evIdx k * (cof k) ^ 7) * 2048 ^ (7 * r + 8 - evIdx k) := by rw [h2048_sp]; ac_rfl
          _ < (24 ^ 7 * 2187 ^ evIdx k) * 2048 ^ (7 * r + 8 - evIdx k) :=
                Nat.mul_lt_mul_of_pos_right h2_11 (Nat.pow_pos (by decide))
          _ ≤ (24 ^ 7 * 2187 ^ evIdx k) * 2187 ^ (7 * r + 8 - evIdx k) :=
                Nat.mul_le_mul_left _ hdiff_le
          _ = 24 ^ 7 * 2187 ^ (7 * r + 8) := by
                rw [Nat.mul_assoc, ← Nat.pow_add, hpow_add]
      have h2426 : 24 ^ 7 * 2187 ^ 8 ≤ 26 ^ 7 * 2048 ^ 8 := by decide
      have h7pow : (cof k * 2048 ^ r) ^ 7 * 2048 ^ 8 < (26 * 2187 ^ r) ^ 7 * 2048 ^ 8 := by
        rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm r 7]
        calc (cof k) ^ 7 * 2048 ^ (7 * r) * 2048 ^ 8
            = 2048 ^ (7 * r + 8) * (cof k) ^ 7 := by rw [Nat.pow_add]; ac_rfl
          _ < 24 ^ 7 * 2187 ^ (7 * r + 8) := h7r8
          _ = (24 ^ 7 * 2187 ^ 8) * 2187 ^ (7 * r) := by rw [Nat.pow_add]; ac_rfl
          _ ≤ (26 ^ 7 * 2048 ^ 8) * 2187 ^ (7 * r) := Nat.mul_le_mul_right _ h2426
          _ = 26 ^ 7 * 2187 ^ (7 * r) * 2048 ^ 8 := by ac_rfl
      have h7lt := Nat.lt_of_mul_lt_mul_right h7pow
      by_cases h : cof k * 2048 ^ r < 26 * 2187 ^ r
      · exact h
      · have hle : 26 * 2187 ^ r ≤ cof k * 2048 ^ r := by omega
        have := Nat.pow_le_pow_left hle 7
        omega
    have hdiv : 2 ^ gap (k + 1) ∣ 3 ^ (4 * r + 2 + δ) * cof k + 1 := by
      refine ⟨cof (k + 1), ?_⟩
      rw [← hgap_eq, syracuse_eq k]
    have hpade := catalan_2adic_bound r δ (cof k) (gap (k + 1)) hδ hdiv
    let M := min (gap (k + 1)) (6 * r + 3)
    have hM_bound : 320 ^ r * 2 ^ M ≤ 1701 * (r + 2) * 19683 ^ r := by
      have h1 : 5 * (15 * 2048) ^ r * 2 ^ M ≤
          80 * (r + 2) * (512 * 2048) ^ r + 324 * (r + 1) * (26 * (864 * 2187) ^ r) := by
        rw [Nat.mul_pow 15, Nat.mul_pow 512, Nat.mul_pow 864]
        calc 5 * (15 ^ r * 2048 ^ r) * 2 ^ M
            = (5 * 15 ^ r * 2 ^ M) * 2048 ^ r := by ac_rfl
          _ ≤ (80 * (r + 2) * 512 ^ r + 324 * (r + 1) * cof k * 864 ^ r) * 2048 ^ r :=
              Nat.mul_le_mul_right _ hpade
          _ = 80 * (r + 2) * (512 ^ r * 2048 ^ r) + 324 * (r + 1) * ((cof k * 2048 ^ r) * 864 ^ r) := by
              rw [Nat.add_mul]; congr 1 <;> ac_rfl
          _ ≤ 80 * (r + 2) * (512 ^ r * 2048 ^ r) + 324 * (r + 1) * ((26 * 2187 ^ r) * 864 ^ r) :=
              Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_of_lt hu_bound))) _
          _ = 80 * (r + 2) * (512 ^ r * 2048 ^ r) + 324 * (r + 1) * (26 * (864 ^ r * 2187 ^ r)) := by
              congr 1; ac_rfl
      have h512le : (512 * 2048) ^ r ≤ (864 * 2187) ^ r := Nat.pow_le_pow_left (by decide) r
      have h2 : 5 * 30720 ^ r * 2 ^ M ≤ 5 * (1701 * (r + 2)) * 1889568 ^ r := by
        calc 5 * 30720 ^ r * 2 ^ M
            = 5 * (15 * 2048) ^ r * 2 ^ M := rfl
          _ ≤ 80 * (r + 2) * (512 * 2048) ^ r + 324 * (r + 1) * (26 * (864 * 2187) ^ r) := h1
          _ ≤ 80 * (r + 2) * (864 * 2187) ^ r + 324 * (r + 1) * (26 * (864 * 2187) ^ r) :=
              Nat.add_le_add_right (Nat.mul_le_mul_left _ h512le) _
          _ = (80 * (r + 2) + 8424 * (r + 1)) * 1889568 ^ r := by
              have hprod : 864 * 2187 = 1889568 := by decide
              have h8424 : 324 * (r + 1) * 26 = 8424 * (r + 1) := by
                rw [Nat.mul_right_comm, show 324 * 26 = 8424 by decide]
              rw [hprod, ← Nat.mul_assoc (324 * (r + 1)) 26, h8424, ← Nat.add_mul]
          _ ≤ (5 * (1701 * (r + 2))) * 1889568 ^ r :=
              Nat.mul_le_mul_right _ (lin_1701 r)
      have h30720 : 30720 ^ r = 96 ^ r * 320 ^ r := by
        rw [show (30720 : Nat) = 96 * 320 by decide, Nat.mul_pow]
      have h1889568 : 1889568 ^ r = 96 ^ r * 19683 ^ r := by
        rw [show (1889568 : Nat) = 96 * 19683 by decide, Nat.mul_pow]
      have h96pos : 0 < 5 * 96 ^ r := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
      have h3 : (5 * 96 ^ r) * (320 ^ r * 2 ^ M) ≤ (5 * 96 ^ r) * (1701 * (r + 2) * 19683 ^ r) := by
        calc (5 * 96 ^ r) * (320 ^ r * 2 ^ M)
            = 5 * (96 ^ r * 320 ^ r) * 2 ^ M := by rw [Nat.mul_assoc 5, ← Nat.mul_assoc (96 ^ r), ← Nat.mul_assoc 5]
          _ = 5 * 30720 ^ r * 2 ^ M := by rw [← h30720]
          _ ≤ 5 * (1701 * (r + 2)) * 1889568 ^ r := h2
          _ = 5 * (1701 * (r + 2)) * (96 ^ r * 19683 ^ r) := by rw [h1889568]
          _ = (5 * 96 ^ r) * (1701 * (r + 2) * 19683 ^ r) := by
              rw [Nat.mul_assoc 5, Nat.mul_left_comm (1701 * (r + 2)) (96 ^ r), ← Nat.mul_assoc 5]
      exact Nat.le_of_mul_le_mul_left h3 h96pos
    have hM25 : 25 * M < 149 * r := by
      have hp25 := Nat.pow_le_pow_left hM_bound 25
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
        Nat.mul_comm r 25, Nat.mul_comm M 25] at hp25
      have habs := pade_poly_absorption r hr
      have hlt : 320 ^ (25 * r) * 2 ^ (25 * M) < 320 ^ (25 * r) * 2 ^ (149 * r) :=
        Nat.lt_of_le_of_lt hp25 habs
      have hlt2 := Nat.lt_of_mul_lt_mul_left hlt
      by_cases h : 25 * M < 149 * r
      · exact h
      · have hle : 149 * r ≤ 25 * M := by omega
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hle
        omega
    have hgap1_le : 100 * gap (k + 1) ≤ 149 * gap k := by
      have hM_eq : M = gap (k + 1) := by
        dsimp [M]
        by_cases hlt : gap (k + 1) ≤ 6 * r + 3
        · exact Nat.min_eq_left hlt
        · have hmeq : min (gap (k + 1)) (6 * r + 3) = 6 * r + 3 := Nat.min_eq_right (by omega)
          dsimp [M] at hM25
          rw [hmeq] at hM25
          omega
      rw [hM_eq] at hM25
      omega
    have helem := evIdx_elementary_step k
    have he1 : evIdx (k + 1) = evIdx k + gap k := evIdx_succ k
    have he2 : evIdx (k + 2) = evIdx (k + 1) + gap (k + 1) := evIdx_succ (k + 1)
    omega

/-- **Unconditional Growth Cap on Even Indices (`11/7 < log_2 3`)**:
For every `k : Nat`, `7 ^ k * evIdx k ≤ 100000 * 11 ^ k`. -/
private theorem evIdx_beats_log2_3 (k : Nat) :
    7 ^ k * evIdx k ≤ 100000 * 11 ^ k := by
  let Good (j : Nat) : Prop := 7 ^ j * evIdx j ≤ 50000 * 11 ^ j
  have hinv : ∀ j, Good j ∨ (0 < j ∧ Good (j - 1) ∧ Good (j + 1)) := by
    intro j
    induction j with
    | zero =>
      left; dsimp [Good, evIdx]; decide
    | succ j ih =>
      rcases ih with hGj | ⟨_, _, hGj1⟩
      · by_cases hsmall : evIdx j < 26000
        · left
          have helem := evIdx_elementary_step j
          have hle : evIdx (j + 1) ≤ 50000 := by omega
          have hpow : 7 ^ (j + 1) ≤ 11 ^ (j + 1) := Nat.pow_le_pow_left (by decide) _
          dsimp [Good]
          calc 7 ^ (j + 1) * evIdx (j + 1)
              ≤ 11 ^ (j + 1) * 50000 := Nat.mul_le_mul hpow hle
            _ = 50000 * 11 ^ (j + 1) := Nat.mul_comm _ _
        · rcases consecutive_gap_step j (by omega) with hstep1 | hstep2
          · left
            dsimp [Good] at hGj ⊢
            calc 7 ^ (j + 1) * evIdx (j + 1)
                = 7 ^ j * (7 * evIdx (j + 1)) := by rw [Nat.pow_succ]; ac_rfl
              _ ≤ 7 ^ j * (11 * evIdx j) := Nat.mul_le_mul_left _ hstep1
              _ = 11 * (7 ^ j * evIdx j) := by ac_rfl
              _ ≤ 11 * (50000 * 11 ^ j) := Nat.mul_le_mul_left 11 hGj
              _ = 50000 * 11 ^ (j + 1) := by rw [Nat.pow_succ]; ac_rfl
          · right
            refine ⟨by omega, by simpa using hGj, ?_⟩
            dsimp [Good] at hGj ⊢
            calc 7 ^ (j + 2) * evIdx (j + 2)
                = 7 ^ j * (49 * evIdx (j + 2)) := by rw [Nat.pow_succ, Nat.pow_succ]; grind
              _ ≤ 7 ^ j * (121 * evIdx j) := Nat.mul_le_mul_left _ hstep2
              _ = 121 * (7 ^ j * evIdx j) := by ac_rfl
              _ ≤ 121 * (50000 * 11 ^ j) := Nat.mul_le_mul_left 121 hGj
              _ = 50000 * 11 ^ (j + 2) := by rw [Nat.pow_succ, Nat.pow_succ]; grind
      · exact Or.inl hGj1
  rcases hinv k with hGk | ⟨hkpos, hGkm1, _⟩
  · dsimp [Good] at hGk; omega
  · have hk1 : (k - 1) + 1 = k := by omega
    have helem := evIdx_elementary_step (k - 1)
    rw [hk1] at helem
    dsimp [Good] at hGkm1
    have h7km1 : 7 ^ (k - 1) ≤ 11 ^ (k - 1) := Nat.pow_le_pow_left (by decide) _
    have h7k : 7 ^ k = 7 * 7 ^ (k - 1) := by
      calc 7 ^ k = 7 ^ ((k - 1) + 1) := by rw [hk1]
        _ = 7 ^ (k - 1) * 7 := Nat.pow_succ _ _
        _ = 7 * 7 ^ (k - 1) := Nat.mul_comm _ _
    have h11k : 11 ^ k = 11 * 11 ^ (k - 1) := by
      calc 11 ^ k = 11 ^ ((k - 1) + 1) := by rw [hk1]
        _ = 11 ^ (k - 1) * 11 := Nat.pow_succ _ _
        _ = 11 * 11 ^ (k - 1) := Nat.mul_comm _ _
    calc 7 ^ k * evIdx k
        = 7 * (7 ^ (k - 1) * evIdx k) := by rw [h7k]; ac_rfl
      _ ≤ 7 * (7 ^ (k - 1) * (2 * evIdx (k - 1) + 5)) := by
          have : evIdx k ≤ 2 * evIdx (k - 1) + 5 := by omega
          exact Nat.mul_le_mul_left 7 (Nat.mul_le_mul_left _ this)
      _ = 14 * (7 ^ (k - 1) * evIdx (k - 1)) + 35 * 7 ^ (k - 1) := by grind
      _ ≤ 14 * (50000 * 11 ^ (k - 1)) + 35 * 11 ^ (k - 1) :=
          Nat.add_le_add (Nat.mul_le_mul_left 14 hGkm1) (Nat.mul_le_mul_left 35 h7km1)
      _ = 700035 * 11 ^ (k - 1) := by omega
      _ ≤ 1100000 * 11 ^ (k - 1) := Nat.mul_le_mul_right _ (by decide)
      _ = 100000 * 11 ^ k := by rw [h11k]; grind

/-- **Public Theorem 1 (Breaking the Elementary `log_2(3)` Barrier via Catalan-Pair 2-adic Pade)**:
For every `a : ℕ → ℕ` with `a 0 = 8` and `∀ n, a (n + 1) = (3 * a n) / 2`, letting
`E_a n = ((List.range n).filter (fun i => a i % 2 == 0)).length`, we have:
`7 ^ E_a n * (n + 1) ≤ 200000 * 11 ^ E_a n`.
Since `11 / 7 = 1.571428... < log_2(3) = 1.584962...`, this yields the effective lower bound
`E(n) ≥ ln((n + 1) / 200000) / ln(11 / 7) ≈ 2.21246 * ln(n) - O(1)`, strictly beating the
elementary positivity ceiling `1 / ln(log_2 3) ≈ 2.17127 * ln(n)`. -/
theorem antihydra_beats_log2_3_barrier
    (a : ℕ → ℕ) (a0 : a 0 = 8) (ha : ∀ n, a (n + 1) = (3 * a n) / 2) (n : ℕ) :
    7 ^ ((List.range n).filter (fun i => a i % 2 == 0)).length * (n + 1) ≤
    200000 * 11 ^ ((List.range n).filter (fun i => a i % 2 == 0)).length := by
  have hEeq : ((List.range n).filter (fun i => a i % 2 == 0)).length = evCountSeq n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih, evCountSeq]
      simp only [List.filter_cons, List.filter_nil, aSeq_unique a a0 ha n]
      by_cases h : aSeq n % 2 = 0
      · simp [h]
      · simp [h]
  rw [hEeq]
  have hn_le : n + 1 ≤ evIdx (evCountSeq n + 1) := by
    obtain ⟨k, h1, h2⟩ := evIdx_locate n
    have hE_ge : k ≤ evCountSeq n := by
      rw [← (evIdx_even_and_between k).2.2]
      exact evCountSeq_mono h1
    have hstep : evIdx (k + 1) ≤ evIdx (evCountSeq n + 1) := evIdx_mono (by omega)
    omega
  have hev := evIdx_beats_log2_3 (evCountSeq n + 1)
  have hmul : 7 * (7 ^ evCountSeq n * (n + 1)) ≤ 7 * (200000 * 11 ^ evCountSeq n) := by
    calc 7 * (7 ^ evCountSeq n * (n + 1))
        = 7 ^ (evCountSeq n + 1) * (n + 1) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ 7 ^ (evCountSeq n + 1) * evIdx (evCountSeq n + 1) := Nat.mul_le_mul_left _ hn_le
      _ ≤ 100000 * 11 ^ (evCountSeq n + 1) := hev
      _ = 1100000 * 11 ^ evCountSeq n := by rw [Nat.pow_succ]; grind
      _ ≤ 1400000 * 11 ^ evCountSeq n := Nat.mul_le_mul_right _ (by decide)
      _ = 7 * (200000 * 11 ^ evCountSeq n) := by grind
  exact Nat.le_of_mul_le_mul_left hmul (by decide)

private theorem two_dvd_mul_three_iff (m : Nat) : 2 ∣ 3 * m ↔ 2 ∣ m := by
  constructor <;> intro ⟨q, hq⟩
  · exact ⟨m / 2, by omega⟩
  · exact ⟨3 * q, by omega⟩

private theorem two_pow_dvd_mul_three : ∀ k m : Nat, 2 ^ k ∣ 3 * m → 2 ^ k ∣ m
  | 0, _, _ => Nat.one_dvd _
  | k + 1, m, ⟨q, hq⟩ => by
    have hm2 : 2 ∣ m := (two_dvd_mul_three_iff m).mp ⟨2 ^ k * q, by
      rw [Nat.pow_succ] at hq; grind⟩
    match hm2 with
    | ⟨m', hm'⟩ =>
      have hdiv : 2 ^ k ∣ 3 * m' := ⟨q, by
        rw [Nat.pow_succ] at hq; grind⟩
      match two_pow_dvd_mul_three k m' hdiv with
      | ⟨r, hr⟩ =>
        refine ⟨r, ?_⟩
        rw [hm', hr, Nat.pow_succ]; ac_rfl

private theorem three_dvd_mul_two_iff (m : Nat) : 3 ∣ 2 * m ↔ 3 ∣ m := by
  constructor <;> intro ⟨q, hq⟩
  · exact ⟨m / 3, by omega⟩
  · exact ⟨2 * q, by omega⟩

private theorem three_pow_dvd_mul_two : ∀ k m : Nat, 3 ^ k ∣ 2 * m → 3 ^ k ∣ m
  | 0, _, _ => Nat.one_dvd _
  | k + 1, m, ⟨q, hq⟩ => by
    have hm3 : 3 ∣ m := (three_dvd_mul_two_iff m).mp ⟨3 ^ k * q, by
      rw [Nat.pow_succ] at hq; grind⟩
    match hm3 with
    | ⟨m', hm'⟩ =>
      have hdiv : 3 ^ k ∣ 2 * m' := ⟨q, by
        rw [Nat.pow_succ] at hq; grind⟩
      match three_pow_dvd_mul_two k m' hdiv with
      | ⟨r, hr⟩ =>
        refine ⟨r, ?_⟩
        rw [hm', hr, Nat.pow_succ]; ac_rfl

private theorem two_pow_dvd_mul_three_pow : ∀ j k m : Nat, 2 ^ k ∣ 3 ^ j * m → 2 ^ k ∣ m
  | 0, _, _, h => by simpa using h
  | j + 1, k, m, h => by
    have h1 : 2 ^ k ∣ 3 * (3 ^ j * m) := by
      rw [Nat.pow_succ] at h
      have heq : 3 ^ j * 3 * m = 3 * (3 ^ j * m) := by ac_rfl
      rwa [← heq]
    exact two_pow_dvd_mul_three_pow j k m (two_pow_dvd_mul_three k _ h1)

private theorem lt_two_pow_self : ∀ n : Nat, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := lt_two_pow_self n
    rw [Nat.pow_succ]
    omega

private theorem two_pow_pos (n : Nat) : 0 < 2 ^ n :=
  Nat.lt_of_le_of_lt (Nat.zero_le n) (lt_two_pow_self n)

private theorem three_pow_pos : ∀ n : Nat, 0 < 3 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := three_pow_pos n
    rw [Nat.pow_succ]
    omega

private theorem two_pow_le_three_pow : ∀ n : Nat, 2 ^ n ≤ 3 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := two_pow_le_three_pow n
    rw [Nat.pow_succ, Nat.pow_succ]
    omega

private theorem two_pow_lt_three_pow : ∀ {n : Nat}, 0 < n → 2 ^ n < 3 ^ n
  | 0, h => by omega
  | 1, _ => by decide
  | n + 2, _ => by
    have ih := two_pow_lt_three_pow (n := n + 1) (by omega)
    have h2 : 2 ^ (n + 2) = 2 ^ (n + 1) * 2 := Nat.pow_succ 2 (n + 1)
    have h3 : 3 ^ (n + 2) = 3 ^ (n + 1) * 3 := Nat.pow_succ 3 (n + 1)
    omega

private theorem pow_le_pow_right_two {i j : Nat} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [Nat.pow_succ]; omega

private theorem lt_of_two_pow_lt_two_pow {i j : Nat} (h : 2 ^ i < 2 ^ j) : i < j := by
  by_cases hij : i < j
  · exact hij
  · have hge : j ≤ i := by omega
    have := pow_le_pow_right_two hge
    omega

/-- Parity indicator `ev a n = 1` if `a n` is even, `0` if `a n` is odd. -/
private def ev (a : Nat → Nat) (n : Nat) : Nat :=
  if a n % 2 = 0 then 1 else 0

/-- Oddness indicator `od a n = 1` if `a n` is odd, `0` if `a n` is even. -/
private def od (a : Nat → Nat) (n : Nat) : Nat :=
  if a n % 2 = 0 then 0 else 1

/-- Cumulative count of even terms among `a 0, ..., a (n - 1)`. -/
private def evenCount (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => evenCount a n + ev a n

/-- Exact telescoping numerator `S_x a n = ∑_{k<n} ev a k * 2^k * 3^(n-1-k)`. -/
private def sumEven (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 3 * sumEven a n + ev a n * 2 ^ n

/-- Exact telescoping numerator `S_a a n = ∑_{k<n} od a k * 2^k * 3^(n-1-k)`. -/
private def sumOdd (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 3 * sumOdd a n + od a n * 2 ^ n

/-- Finite-precision Mahler fractional-part numerator:
    `R_M(n) = ∑_{j=0}^{M-1} ev a (n + j) * 2^j * 3^(M - 1 - j)`.
    Approximates `3^M * r_n` with exact error `2^M * r_{n+M} ∈ (0, 2^M)`. -/
private def mahlerNum (a : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | M + 1, n => 3 * mahlerNum a M n + ev a (n + M) * 2 ^ M

/-- Finite sum `∑_{k=0}^{N-1} f k` on `Nat`. -/
private def sumNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => sumNat f N + f N

/-- Finite sum `∑_{k=0}^{N-1} f k` on `Int`. -/
private def sumInt (f : Nat → Int) : Nat → Int
  | 0 => 0
  | N + 1 => sumInt f N + f N

private theorem a_ge_two {a : Nat → Nat} (h0 : 2 ≤ a 0) (ha : ∀ n, a (n + 1) = 3 * a n / 2) :
    ∀ n, 2 ≤ a n
  | 0 => h0
  | n + 1 => by
    have ih := a_ge_two h0 ha n
    rw [ha n]
    omega

private theorem x_step {a : Nat → Nat} (h0 : 2 ≤ a 0) (ha : ∀ n, a (n + 1) = 3 * a n / 2) (n : Nat) :
    2 * (a (n + 1) - 1) = 3 * (a n - 1) + ev a n := by
  have hge := a_ge_two h0 ha n
  have hs := ha n
  unfold ev
  split <;> omega

private theorem a_step {a : Nat → Nat} (ha : ∀ n, a (n + 1) = 3 * a n / 2) (n : Nat) :
    2 * a (n + 1) + od a n = 3 * a n := by
  have hs := ha n
  unfold od
  split <;> omega

/-- Exact base-(2,3,3/2) telescoping for `a_n`:
    `2^n * a n + ∑_{k<n} o_k 2^k 3^{n-1-k} = a 0 * 3^n`. -/
private theorem telescoping_a {a : Nat → Nat} (ha : ∀ n, a (n + 1) = 3 * a n / 2) :
    ∀ n, 2 ^ n * a n + sumOdd a n = a 0 * 3 ^ n
  | 0 => by simp [sumOdd]
  | n + 1 => by
    have ih := telescoping_a ha n
    have hs := a_step ha n
    simp only [sumOdd, Nat.pow_succ]
    grind

/-- Relative telescoping over `L` steps starting at `t`:
    `2^L * (a (t + L) - 1) = 3^L * (a t - 1) + mahlerNum a L t`. -/
private theorem telescoping_rel {a : Nat → Nat} (h0 : 2 ≤ a 0) (ha : ∀ n, a (n + 1) = 3 * a n / 2) :
    ∀ L t : Nat, 2 ^ L * (a (t + L) - 1) = 3 ^ L * (a t - 1) + mahlerNum a L t
  | 0, t => by simp [mahlerNum]
  | L + 1, t => by
    have ih := telescoping_rel h0 ha L t
    have hs := x_step h0 ha (t + L)
    rw [show t + (L + 1) = t + L + 1 by omega]
    simp only [mahlerNum, Nat.pow_succ]
    grind

private theorem mahlerNum_eq_of_eq {a : Nat → Nat} {L t₁ t₂ : Nat}
    (h : ∀ j < L, ev a (t₁ + j) = ev a (t₂ + j)) :
    mahlerNum a L t₁ = mahlerNum a L t₂ := by
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [mahlerNum]
    rw [ih (fun j hj => h j (by omega)), h L (by omega)]

/-- Under one period of a length-`L` word with numerator `P = mahlerNum a L t`,
    the affine invariant `Y(t) = (3^L - 2^L) * (a t - 1) + P` scales exactly by `(3/2)^L`. -/
private theorem periodic_word_scale {a : Nat → Nat} (h0 : 2 ≤ a 0) (ha : ∀ n, a (n + 1) = 3 * a n / 2)
    {L t : Nat} (hL : 0 < L) :
    2 ^ L * ((3 ^ L - 2 ^ L) * (a (t + L) - 1) + mahlerNum a L t) =
      3 ^ L * ((3 ^ L - 2 ^ L) * (a t - 1) + mahlerNum a L t) := by
  have hlt := two_pow_lt_three_pow hL
  have hrel := telescoping_rel h0 ha L t
  have hQ : (3 ^ L - 2 ^ L) + 2 ^ L = 3 ^ L := by omega
  have h1 : 2 ^ L * ((3 ^ L - 2 ^ L) * (a (t + L) - 1)) =
      (3 ^ L - 2 ^ L) * (2 ^ L * (a (t + L) - 1)) := by ac_rfl
  have h2 : 3 ^ L * ((3 ^ L - 2 ^ L) * (a t - 1)) =
      (3 ^ L - 2 ^ L) * (3 ^ L * (a t - 1)) := by ac_rfl
  rw [Nat.mul_add, Nat.mul_add, h1, h2, hrel, Nat.mul_add]
  have h3 : (3 ^ L - 2 ^ L) * mahlerNum a L t + 2 ^ L * mahlerNum a L t =
      3 ^ L * mahlerNum a L t := by
    rw [← Nat.add_mul, hQ]
  omega

/-- Repeating a length-`L` parity word `k` consecutive times starting at `t` forces
    `2^(k*L) ∣ ((3^L - 2^L) * (a t - 1) + mahlerNum a L t)`. -/
private theorem periodic_shadowing_dvd {a : Nat → Nat} (h0 : 2 ≤ a 0) (ha : ∀ n, a (n + 1) = 3 * a n / 2)
    {L : Nat} (hL : 0 < L) :
    ∀ k t : Nat,
      (∀ m < k, ∀ j < L, ev a (t + m * L + j) = ev a (t + j)) →
      2 ^ (k * L) ∣ ((3 ^ L - 2 ^ L) * (a t - 1) + mahlerNum a L t)
  | 0, _, _ => by simp
  | 1, t, _ => by
    have hsc := periodic_word_scale h0 ha (t := t) hL
    have hd : 2 ^ L ∣ 3 ^ L * ((3 ^ L - 2 ^ L) * (a t - 1) + mahlerNum a L t) :=
      ⟨(3 ^ L - 2 ^ L) * (a (t + L) - 1) + mahlerNum a L t, hsc.symm⟩
    simpa [Nat.one_mul] using two_pow_dvd_mul_three_pow L L _ hd
  | k + 2, t, hper => by
    have htail_per : ∀ m < k + 1, ∀ j < L, ev a (t + L + m * L + j) = ev a (t + L + j) := by
      intro m hm j hj
      have h1 := hper (m + 1) (by omega) j hj
      have h2 := hper 1 (by omega) j hj
      have he1 : t + L + m * L + j = t + (m + 1) * L + j := by grind
      have he2 : t + L + j = t + 1 * L + j := by rw [Nat.one_mul]
      rw [he1, he2, h1, h2]
    have htail_dvd := periodic_shadowing_dvd h0 ha hL (k + 1) (t + L) htail_per
    have hPeq : mahlerNum a L (t + L) = mahlerNum a L t := by
      apply mahlerNum_eq_of_eq
      intro j hj
      have h1 := hper 1 (by omega) j hj
      simpa [Nat.one_mul] using h1
    rw [hPeq] at htail_dvd
    have hsc := periodic_word_scale h0 ha (t := t) hL
    have hd : 2 ^ ((k + 2) * L) ∣ 3 ^ L * ((3 ^ L - 2 ^ L) * (a t - 1) + mahlerNum a L t) := by
      match htail_dvd with
      | ⟨q, hq⟩ =>
        refine ⟨q, ?_⟩
        rw [← hsc, hq, show (k + 2) * L = L + (k + 1) * L by grind, Nat.pow_add, Nat.mul_assoc]
    exact two_pow_dvd_mul_three_pow L _ _ hd

private theorem mahlerNum_le (a : Nat → Nat) : ∀ L t : Nat, mahlerNum a L t + 2 ^ L ≤ 3 ^ L
  | 0, _ => by simp [mahlerNum]
  | L + 1, t => by
    have ih := mahlerNum_le a L t
    have hev : ev a (t + L) ≤ 1 := by unfold ev; split <;> omega
    simp only [mahlerNum, Nat.pow_succ]
    have hmul : ev a (t + L) * 2 ^ L ≤ 1 * 2 ^ L := Nat.mul_le_mul_right _ hev
    omega

/-- Universal Periodic-Shadowing Cap: repeating ANY length-`L` parity word `k` times from `t`
    satisfies `2^(t + k*L) < a 0 * 3^(t + L)` (for Antihydra `a 0 = 8`: `2^(t + k*L) < 8 * 3^(t + L)`). -/
private theorem periodic_shadowing_bound {a : Nat → Nat} (h0 : 2 ≤ a 0) (ha : ∀ n, a (n + 1) = 3 * a n / 2)
    {L k t : Nat} (hL : 0 < L)
    (hper : ∀ m < k, ∀ j < L, ev a (t + m * L + j) = ev a (t + j)) :
    2 ^ (t + k * L) < a 0 * 3 ^ (t + L) := by
  have hdvd := periodic_shadowing_dvd h0 ha hL k t hper
  have hltQ := two_pow_lt_three_pow hL
  have hge := a_ge_two h0 ha t
  have hposY : 0 < (3 ^ L - 2 ^ L) * (a t - 1) + mahlerNum a L t := by
    have h1 : 1 ≤ 3 ^ L - 2 ^ L := by omega
    have h2 : 1 ≤ a t - 1 := by omega
    have h3 : 1 ≤ (3 ^ L - 2 ^ L) * (a t - 1) := Nat.mul_le_mul h1 h2
    omega
  have hleY : 2 ^ (k * L) ≤ (3 ^ L - 2 ^ L) * (a t - 1) + mahlerNum a L t :=
    Nat.le_of_dvd hposY hdvd
  have hP := mahlerNum_le a L t
  have hbound : (3 ^ L - 2 ^ L) * (a t - 1) + mahlerNum a L t ≤ (3 ^ L - 2 ^ L) * a t := by
    have ha_eq : a t = (a t - 1) + 1 := by omega
    conv => rhs; rw [ha_eq, Nat.mul_add, Nat.mul_one]
    omega
  have hmul : 2 ^ (t + k * L) ≤ 2 ^ t * ((3 ^ L - 2 ^ L) * a t) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_left _ (Nat.le_trans hleY hbound)
  have hta := telescoping_a ha t
  have h2a : 2 ^ t * a t ≤ a 0 * 3 ^ t := by omega
  have hlt3 : 3 ^ L - 2 ^ L < 3 ^ L := by
    have := two_pow_pos L; omega
  have hpos_a : 0 < a 0 * 3 ^ t := Nat.mul_pos (by omega) (three_pow_pos t)
  calc
    2 ^ (t + k * L) ≤ (3 ^ L - 2 ^ L) * (2 ^ t * a t) := by
      have : 2 ^ t * ((3 ^ L - 2 ^ L) * a t) = (3 ^ L - 2 ^ L) * (2 ^ t * a t) := by ac_rfl
      omega
    _ ≤ (3 ^ L - 2 ^ L) * (a 0 * 3 ^ t) := Nat.mul_le_mul_left _ h2a
    _ < 3 ^ L * (a 0 * 3 ^ t) := Nat.mul_lt_mul_of_pos_right hlt3 hpos_a
    _ = a 0 * 3 ^ (t + L) := by rw [Nat.pow_add]; ac_rfl

/-- Corollary: NO orbit with `a 0 ≥ 2` can ever have eventually periodic parity! -/
private theorem no_eventually_periodic_parity {a : Nat → Nat} (h0 : 2 ≤ a 0)
    (ha : ∀ n, a (n + 1) = 3 * a n / 2) {L t : Nat} (hL : 0 < L) :
    ¬ (∀ m : Nat, ∀ j < L, ev a (t + m * L + j) = ev a (t + j)) := by
  intro hall
  let B := a 0 * 3 ^ (t + L)
  have hcap := periodic_shadowing_bound h0 ha (k := B) hL (fun m _ j hj => hall m j hj)
  have hB : B ≤ t + B * L := by
    have : B * 1 ≤ B * L := Nat.mul_le_mul_left B hL
    omega
  have hpow := Nat.lt_of_lt_of_le (lt_two_pow_self B) (pow_le_pow_right_two hB)
  omega

private theorem mahlerNum_head (a : Nat → Nat) :
    ∀ M n : Nat, mahlerNum a (M + 1) n = ev a n * 3 ^ M + 2 * mahlerNum a M (n + 1)
  | 0, n => by simp [mahlerNum]
  | M + 1, n => by
    have ih := mahlerNum_head a M n
    change 3 * mahlerNum a (M + 1) n + ev a (n + (M + 1)) * 2 ^ (M + 1) =
      ev a n * 3 ^ (M + 1) + 2 * (3 * mahlerNum a M (n + 1) + ev a (n + 1 + M) * 2 ^ M)
    rw [ih, show n + 1 + M = n + (M + 1) by omega, Nat.pow_succ, Nat.pow_succ]
    grind

/-- Exact 1-step Mahler shift equation (in `Nat`):
    `3 * R_M(n) + e_{n+M} * 2^M = e_n * 3^M + 2 * R_M(n+1)`. -/
private theorem mahlerNum_shift (a : Nat → Nat) (M n : Nat) :
    3 * mahlerNum a M n + ev a (n + M) * 2 ^ M = ev a n * 3 ^ M + 2 * mahlerNum a M (n + 1) := by
  have h1 : mahlerNum a (M + 1) n = 3 * mahlerNum a M n + ev a (n + M) * 2 ^ M := rfl
  rw [← h1]
  exact mahlerNum_head a M n

/-- Exact Finite-Precision Mahler Balance Identity (for ALL `M, N : Nat`, ANY orbit `a, b`):
    `3^M * b(N) = ∑_{n<N} (3 * R_M(n) - 3^M) + 6 * (R_M(0) - R_M(N)) + 3 * 2^M * ∑_{n<N} e_{n+M}`. -/
private theorem mahler_balance_identity {a : Nat → Nat} {b : Nat → Int}
    (hb0 : b 0 = 0)
    (hb : ∀ n, b (n + 1) = if a n % 2 = 0 then b n + 2 else b n - 1)
    (M : Nat) :
    ∀ N : Nat,
      ((3 ^ M : Nat) : Int) * b N =
        sumInt (fun n => 3 * (mahlerNum a M n : Int) - ((3 ^ M : Nat) : Int)) N +
        6 * ((mahlerNum a M 0 : Int) - (mahlerNum a M N : Int)) +
        3 * ((2 ^ M : Nat) : Int) * (sumNat (fun n => ev a (n + M)) N : Int)
  | 0 => by simp [hb0, sumInt, sumNat]
  | N + 1 => by
    have ih := mahler_balance_identity hb0 hb M N
    have hstep_b : b (N + 1) = b N + 3 * (ev a N : Int) - 1 := by
      rw [hb N]; unfold ev; split <;> omega
    have hshift := mahlerNum_shift a M N
    have hshiftZ : (3 : Int) * (mahlerNum a M N : Int) + (ev a (N + M) : Int) * ((2 ^ M : Nat) : Int) =
        (ev a N : Int) * ((3 ^ M : Nat) : Int) + 2 * (mahlerNum a M (N + 1) : Int) := by
      have hcast := congrArg (fun x : Nat => (x : Int)) hshift
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hcast
      exact hcast
    simp only [sumInt, sumNat, Nat.cast_add]
    rw [hstep_b]
    linear_combination ih - 3 * hshiftZ

/-- First 7 parities of Antihydra (`a 0 = 8`): `e_0..e_6 = 1, 1, 1, 0, 1, 1, 1`. -/
private theorem antihydra_first_seven {a : Nat → Nat} (h0 : a 0 = 8)
    (ha : ∀ n, a (n + 1) = 3 * a n / 2) :
    ev a 0 = 1 ∧ ev a 1 = 1 ∧ ev a 2 = 1 ∧ ev a 3 = 0 ∧ ev a 4 = 1 ∧ ev a 5 = 1 ∧ ev a 6 = 1 := by
  have a1 : a 1 = 12 := by rw [ha 0, h0]
  have a2 : a 2 = 18 := by rw [ha 1, a1]
  have a3 : a 3 = 27 := by rw [ha 2, a2]
  have a4 : a 4 = 40 := by rw [ha 3, a3]
  have a5 : a 5 = 60 := by rw [ha 4, a4]
  have a6 : a 6 = 90 := by rw [ha 5, a5]
  simp [ev, h0, a1, a2, a3, a4, a5, a6]

private def mahlerExactWeight (a : Nat → Nat) (M n : Nat) : Nat :=
  mahlerNum a M n + 2 ^ M * ev a (n + M)

/-- Exact value `R_3(0) = 19 = 3^3 - 2^3` for Antihydra (`a 0 = 8`). -/
private theorem antihydra_R3_zero {a : Nat → Nat} (h0 : a 0 = 8) (ha : ∀ n, a (n + 1) = 3 * a n / 2) :
    mahlerNum a 3 0 = 19 := by
  have ⟨e0, e1, e2, _, _, _, _⟩ := antihydra_first_seven h0 ha
  simp [mahlerNum, e0, e1, e2]

private theorem sumNat_exactWeight (a : Nat → Nat) (M : Nat) :
    ∀ N : Nat, sumNat (mahlerExactWeight a M) N =
      sumNat (fun n => mahlerNum a M n) N + 2 ^ M * sumNat (fun n => ev a (n + M)) N
  | 0 => by simp [sumNat]
  | N + 1 => by
    have ih := sumNat_exactWeight a M N
    simp only [sumNat, mahlerExactWeight]
    grind

private theorem mahler_exact_balance_identity {a : Nat → Nat} {b : Nat → Int}
    (hb0 : b 0 = 0)
    (hb : ∀ n, b (n + 1) = if a n % 2 = 0 then b n + 2 else b n - 1)
    (M N : Nat) :
    ((3 ^ M : Nat) : Int) * b N =
      3 * (sumNat (mahlerExactWeight a M) N : Int) - (N : Int) * ((3 ^ M : Nat) : Int) +
      6 * ((mahlerNum a M 0 : Int) - (mahlerNum a M N : Int)) := by
  have hid := mahler_balance_identity hb0 hb M N
  have hsumW := sumNat_exactWeight a M N
  have hsumR : ∀ k : Nat,
      sumInt (fun n => 3 * (mahlerNum a M n : Int) - ((3 ^ M : Nat) : Int)) k =
        3 * (sumNat (fun n => mahlerNum a M n) k : Int) - (k : Int) * ((3 ^ M : Nat) : Int) := by
    intro k
    induction k with
    | zero => simp [sumInt, sumNat]
    | succ k ih =>
      simp only [sumInt, sumNat, Nat.cast_add, Nat.cast_one]
      linear_combination ih
  have hsumWZ : (sumNat (mahlerExactWeight a M) N : Int) =
      (sumNat (fun n => mahlerNum a M n) N : Int) +
      ((2 ^ M : Nat) : Int) * (sumNat (fun n => ev a (n + M)) N : Int) := by
    have hcast := congrArg (fun x : Nat => (x : Int)) hsumW
    simp only [Nat.cast_add, Nat.cast_mul] at hcast
    exact hcast
  rw [hsumR N] at hid
  linear_combination hid - 3 * hsumWZ

private theorem mahlerNum_prepend_100 {a : Nat → Nat} {L k : Nat}
    (h0 : ev a k = 1) (h1 : ev a (k + 1) = 0) (h2 : ev a (k + 2) = 0) :
    mahlerNum a (L + 3) k = 9 * 3 ^ L + 8 * mahlerNum a L (k + 3) := by
  have s1 := mahlerNum_head a (L + 2) k
  have s2 := mahlerNum_head a (L + 1) (k + 1)
  have s3 := mahlerNum_head a L (k + 2)
  rw [h0] at s1; rw [h1] at s2; rw [h2] at s3
  rw [show k + 1 + 1 = k + 2 by omega] at s2
  rw [show k + 2 + 1 = k + 3 by omega] at s3
  rw [s1, s2, s3]
  have hp : 3 ^ (L + 2) = 9 * 3 ^ L := by rw [Nat.pow_succ, Nat.pow_succ]; omega
  rw [hp]; omega

private theorem mahlerNum_prepend_101000 {a : Nat → Nat} {L k : Nat}
    (h0 : ev a k = 1) (h1 : ev a (k + 1) = 0) (h2 : ev a (k + 2) = 1)
    (h3 : ev a (k + 3) = 0) (h4 : ev a (k + 4) = 0) (h5 : ev a (k + 5) = 0) :
    mahlerNum a (L + 6) k = 351 * 3 ^ L + 64 * mahlerNum a L (k + 6) := by
  have s1 := mahlerNum_head a (L + 5) k
  have s2 := mahlerNum_head a (L + 4) (k + 1)
  have s3 := mahlerNum_head a (L + 3) (k + 2)
  have s4 := mahlerNum_head a (L + 2) (k + 3)
  have s5 := mahlerNum_head a (L + 1) (k + 4)
  have s6 := mahlerNum_head a L (k + 5)
  rw [h0] at s1; rw [h1] at s2; rw [h2] at s3
  rw [h3] at s4; rw [h4] at s5; rw [h5] at s6
  rw [show k + 1 + 1 = k + 2 by omega] at s2
  rw [show k + 2 + 1 = k + 3 by omega] at s3
  rw [show k + 3 + 1 = k + 4 by omega] at s4
  rw [show k + 4 + 1 = k + 5 by omega] at s5
  rw [show k + 5 + 1 = k + 6 by omega] at s6
  rw [s1, s2, s3, s4, s5, s6]
  have hp5 : 3 ^ (L + 5) = 243 * 3 ^ L := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; omega
  have hp3 : 3 ^ (L + 3) = 27 * 3 ^ L := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; omega
  rw [hp5, hp3]; omega

/-- Key invariant on `(100)^m 101`: `19 * R_{3m+3}(k) > 9 * 3^(3m+3)`. -/
private theorem block_100_chain_exceeds {a : Nat → Nat} :
    ∀ m k : Nat,
      (∀ j < m, ev a (k + 3 * j) = 1 ∧ ev a (k + 3 * j + 1) = 0 ∧ ev a (k + 3 * j + 2) = 0) →
      ev a (k + 3 * m) = 1 → ev a (k + 3 * m + 1) = 0 → ev a (k + 3 * m + 2) = 1 →
      9 * 3 ^ (3 * m + 3) < 19 * mahlerNum a (3 * m + 3) k
  | 0, k, _, e0, e1, e2 => by
    simp only [Nat.mul_zero, Nat.add_zero] at e0 e1 e2 ⊢
    have hR : mahlerNum a 3 k = 13 := by
      simp [mahlerNum, e0, e1, e2]
    rw [hR]; decide
  | m + 1, k, hchain, e0, e1, e2 => by
    have ⟨c0, c1, c2⟩ := hchain 0 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at c0 c1 c2
    have htail_chain : ∀ j < m,
        ev a (k + 3 + 3 * j) = 1 ∧ ev a (k + 3 + 3 * j + 1) = 0 ∧ ev a (k + 3 + 3 * j + 2) = 0 := by
      intro j hj
      have hc := hchain (j + 1) (by omega)
      have hA : k + 3 + 3 * j = k + 3 * (j + 1) := by omega
      rw [hA]; exact hc
    have ih := block_100_chain_exceeds m (k + 3) htail_chain
      (by simpa [show k + 3 + 3 * m = k + 3 * (m + 1) by omega] using e0)
      (by simpa [show k + 3 + 3 * m + 1 = k + 3 * (m + 1) + 1 by omega] using e1)
      (by simpa [show k + 3 + 3 * m + 2 = k + 3 * (m + 1) + 2 by omega] using e2)
    have hpre := mahlerNum_prepend_100 (L := 3 * m + 3) c0 c1 c2
    rw [show 3 * (m + 1) + 3 = (3 * m + 3) + 3 by omega, hpre]
    have hp3 : 3 ^ ((3 * m + 3) + 3) = 27 * 3 ^ (3 * m + 3) := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; omega
    rw [hp3]
    omega

/-- Word `101000 (100)^m 101` strictly exceeds `805 / 1539` for EVERY `m ≥ 0`! -/
private theorem word_101000_chain_exceeds_805_1539 {a : Nat → Nat} {k m : Nat}
    (h0 : ev a k = 1) (h1 : ev a (k + 1) = 0) (h2 : ev a (k + 2) = 1)
    (h3 : ev a (k + 3) = 0) (h4 : ev a (k + 4) = 0) (h5 : ev a (k + 5) = 0)
    (hchain : ∀ j < m, ev a (k + 6 + 3 * j) = 1 ∧ ev a (k + 6 + 3 * j + 1) = 0 ∧ ev a (k + 6 + 3 * j + 2) = 0)
    (e0 : ev a (k + 6 + 3 * m) = 1) (e1 : ev a (k + 6 + 3 * m + 1) = 0) (e2 : ev a (k + 6 + 3 * m + 2) = 1) :
    805 * 3 ^ (3 * m + 9) < 1539 * mahlerNum a (3 * m + 9) k := by
  have hsub := block_100_chain_exceeds m (k + 6) hchain e0 e1 e2
  have hpre := mahlerNum_prepend_101000 (L := 3 * m + 3) h0 h1 h2 h3 h4 h5
  rw [show 3 * m + 9 = (3 * m + 3) + 6 by omega, hpre]
  have hp6 : 3 ^ ((3 * m + 3) + 6) = 729 * 3 ^ (3 * m + 3) := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; omega
  rw [hp6]
  omega

/-- Classical least-witness finder (pure core Lean 4, no Mathlib). -/
private theorem exists_least_of_exists (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ j < m, ¬ P j := by
  match h with
  | ⟨n, hn⟩ =>
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hlt : ∃ j < n, P j
      · match hlt with
        | ⟨j, hjn, hj⟩ => exact ih j hjn hj
      · refine ⟨n, hn, fun j hjn hPj => hlt ⟨j, hjn, hPj⟩⟩

private theorem not_forall_imp_exists_not (P : Nat → Prop) (h : ¬ ∀ n, P n) : ∃ n, ¬ P n :=
  Classical.byContradiction fun hne => h fun n =>
    Classical.byContradiction fun hnp => hne ⟨n, hnp⟩

/-- Every orbit (`a 0 ≥ 2`) has an even term at or after any index `k`. -/
private theorem exists_even_ge {a : Nat → Nat} (h0 : 2 ≤ a 0) (ha : ∀ n, a (n + 1) = 3 * a n / 2)
    (k : Nat) : ∃ m, ev a (k + m) = 1 := by
  have hnot := no_eventually_periodic_parity h0 ha (L := 1) (t := k) (by omega)
  by_cases hk : ev a k = 1
  · exact ⟨0, by simpa using hk⟩
  · have hk0 : ev a k = 0 := by unfold ev at hk ⊢; split at hk <;> simp_all
    apply Classical.byContradiction
    intro hno
    apply hnot
    intro m j hj
    have hj0 : j = 0 := by omega
    subst hj0
    rw [Nat.mul_one, Nat.add_zero, Nat.add_zero, hk0]
    have hne : ev a (k + m) ≠ 1 := fun h => hno ⟨m, h⟩
    unfold ev at hne ⊢; split at hne <;> simp_all

/-- Every orbit (`a 0 ≥ 2`) breaks any `1001` chain in finite steps. -/
private theorem exists_break_100 {a : Nat → Nat} (h0 : 2 ≤ a 0) (ha : ∀ n, a (n + 1) = 3 * a n / 2)
    (k : Nat) :
    ∃ m, ¬ (ev a (k + 3 * m) = 1 ∧ ev a (k + 3 * m + 1) = 0 ∧
            ev a (k + 3 * m + 2) = 0 ∧ ev a (k + 3 * m + 3) = 1) := by
  apply not_forall_imp_exists_not
  intro hall
  apply no_eventually_periodic_parity h0 ha (L := 3) (t := k) (by omega)
  intro m j hj
  have ⟨c0, c1, c2, _⟩ := hall m
  have ⟨d0, d1, d2, _⟩ := hall 0
  simp only [Nat.mul_zero, Nat.add_zero] at d0 d1 d2
  rw [Nat.mul_comm m 3]
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · simp [c0, d0]
  · simp [c1, d1]
  · simp [c2, d2]

private theorem b_step_ev {a : Nat → Nat} {b : Nat → Int}
    (hb : ∀ n, b (n + 1) = if a n % 2 = 0 then b n + 2 else b n - 1) (n : Nat) :
    b (n + 1) = b n + 3 * (ev a n : Int) - 1 := by
  rw [hb n]; unfold ev; split <;> omega

private theorem b_after_odd_run {a : Nat → Nat} {b : Nat → Int}
    (hb : ∀ n, b (n + 1) = if a n % 2 = 0 then b n + 2 else b n - 1) (s : Nat) :
    ∀ d : Nat, (∀ j < d, ev a (s + j) = 0) → b (s + d) = b s - (d : Int)
  | 0, _ => by simp
  | d + 1, hodd => by
    rw [show s + (d + 1) = (s + d) + 1 by omega, b_step_ev hb,
        hodd d (by omega), b_after_odd_run hb s d (fun j hj => hodd j (by omega))]
    omega

private theorem b_after_100_chain {a : Nat → Nat} {b : Nat → Int}
    (hb : ∀ n, b (n + 1) = if a n % 2 = 0 then b n + 2 else b n - 1) (k : Nat) :
    ∀ m : Nat,
      (∀ j < m, ev a (k + 3 * j) = 1 ∧ ev a (k + 3 * j + 1) = 0 ∧ ev a (k + 3 * j + 2) = 0) →
      b (k + 3 * m) = b k
  | 0, _ => by simp
  | m + 1, hchain => by
    have ih := b_after_100_chain hb k m (fun j hj => hchain j (by omega))
    have ⟨c0, c1, c2⟩ := hchain m (by omega)
    have s1 := b_step_ev hb (k + 3 * m)
    have s2 := b_step_ev hb (k + 3 * m + 1)
    have s3 := b_step_ev hb (k + 3 * m + 2)
    rw [c0] at s1; rw [c1] at s2; rw [c2] at s3
    rw [show k + 3 * (m + 1) = k + 3 * m + 2 + 1 by omega]
    rw [show k + 3 * m + 1 + 1 = k + 3 * m + 2 by omega] at s2
    omega

private theorem ev_eq_zero_or_one (a : Nat → Nat) (n : Nat) : ev a n = 0 ∨ ev a n = 1 := by
  unfold ev; split <;> simp

/-- Under the no-exceeding-805/1539 assumption on `[N₀, ∞)`, from EVERY even index `k ≥ N₀`
    there exists a strictly larger even index `k' > k` with `b k' ≤ b k - 1`. -/
private theorem exists_strict_b_drop {a : Nat → Nat} {b : Nat → Int}
    (h0 : 2 ≤ a 0) (ha : ∀ n, a (n + 1) = 3 * a n / 2)
    (hb : ∀ n, b (n + 1) = if a n % 2 = 0 then b n + 2 else b n - 1)
    {N₀ : Nat}
    (hcap : ∀ n ≥ N₀, ∀ L ≥ 2, 1539 * mahlerNum a L n ≤ 805 * 3 ^ L)
    {k : Nat} (hkN : N₀ ≤ k) (hke : ev a k = 1) :
    ∃ k', k < k' ∧ ev a k' = 1 ∧ b k' ≤ b k - 1 := by
  have no11 : ∀ n ≥ N₀, ev a n = 1 → ev a (n + 1) = 0 := by
    intro n hn e0
    rcases ev_eq_zero_or_one a (n + 1) with e1 | e1
    · exact e1
    · have hR : mahlerNum a 2 n = 5 := by simp [mahlerNum, e0, e1]
      have hc := hcap n hn 2 (by omega)
      rw [hR] at hc; omega
  have no10101 : ∀ n ≥ N₀, ev a n = 1 → ev a (n + 1) = 0 → ev a (n + 2) = 1 →
      ev a (n + 3) = 0 → ev a (n + 4) = 0 := by
    intro n hn e0 e1 e2 e3
    rcases ev_eq_zero_or_one a (n + 4) with e4 | e4
    · exact e4
    · have hR : mahlerNum a 5 n = 133 := by simp [mahlerNum, e0, e1, e2, e3, e4]
      have hc := hcap n hn 5 (by omega)
      rw [hR] at hc; omega
  have no101001 : ∀ n ≥ N₀, ev a n = 1 → ev a (n + 1) = 0 → ev a (n + 2) = 1 →
      ev a (n + 3) = 0 → ev a (n + 4) = 0 → ev a (n + 5) = 0 := by
    intro n hn e0 e1 e2 e3 e4
    rcases ev_eq_zero_or_one a (n + 5) with e5 | e5
    · exact e5
    · have hR : mahlerNum a 6 n = 383 := by simp [mahlerNum, e0, e1, e2, e3, e4, e5]
      have hc := hcap n hn 6 (by omega)
      rw [hR] at hc; omega
  have jump_from_1000 : ∀ p, k ≤ p → b p = b k →
      ev a p = 1 → ev a (p + 1) = 0 → ev a (p + 2) = 0 → ev a (p + 3) = 0 →
      ∃ k', k < k' ∧ ev a k' = 1 ∧ b k' ≤ b k - 1 := by
    intro p hkp hbp ep0 ep1 ep2 ep3
    match exists_least_of_exists (fun d => ev a (p + 1 + d) = 1) (exists_even_ge h0 ha (p + 1)) with
    | ⟨d, hd1, hdmin⟩ =>
      have hodd : ∀ j < d, ev a (p + 1 + j) = 0 := by
        intro j hj
        rcases ev_eq_zero_or_one a (p + 1 + j) with hz | ho
        · exact hz
        · exact False.elim (hdmin j hj ho)
      have hd3 : 3 ≤ d := by
        by_cases h0d : d = 0
        · subst h0d; simp at hd1; omega
        · by_cases h1d : d = 1
          · subst h1d; simp [show p + 1 + 1 = p + 2 by omega] at hd1; omega
          · by_cases h2d : d = 2
            · subst h2d; simp [show p + 1 + 2 = p + 3 by omega] at hd1; omega
            · omega
      have hb1 := b_step_ev hb p
      rw [ep0] at hb1
      have hbd := b_after_odd_run hb (p + 1) d hodd
      exact ⟨p + 1 + d, by omega, hd1, by omega⟩
  match exists_least_of_exists
      (fun m => ¬ (ev a (k + 3 * m) = 1 ∧ ev a (k + 3 * m + 1) = 0 ∧
                   ev a (k + 3 * m + 2) = 0 ∧ ev a (k + 3 * m + 3) = 1))
      (exists_break_100 h0 ha k) with
  | ⟨m, hm_break, hm_min⟩ =>
    have hchain : ∀ j < m, ev a (k + 3 * j) = 1 ∧ ev a (k + 3 * j + 1) = 0 ∧
        ev a (k + 3 * j + 2) = 0 := by
      intro j hj
      have h := Classical.byContradiction (hm_min j hj)
      exact ⟨h.1, h.2.1, h.2.2.1⟩
    let q := k + 3 * m
    have hq_ev : ev a q = 1 := by
      cases m with
      | zero => simpa [q] using hke
      | succ m0 =>
        have h := Classical.byContradiction (hm_min m0 (by omega))
        simpa [q, show k + 3 * (m0 + 1) = k + 3 * m0 + 3 by omega] using h.2.2.2
    have hbq : b q = b k := b_after_100_chain hb k m hchain
    have hq1 : ev a (q + 1) = 0 := no11 q (by omega) hq_ev
    rcases ev_eq_zero_or_one a (q + 2) with hq2 | hq2
    · have hq3 : ev a (q + 3) = 0 := by
        rcases ev_eq_zero_or_one a (q + 3) with hz | ho
        · exact hz
        · exact False.elim (hm_break ⟨hq_ev, hq1, hq2, ho⟩)
      exact jump_from_1000 q (by omega) hbq hq_ev hq1 hq2 hq3
    · have hq3 : ev a (q + 3) = 0 := no11 (q + 2) (by omega) hq2
      have hq4 : ev a (q + 4) = 0 := no10101 q (by omega) hq_ev hq1 hq2 hq3
      have hq5 : ev a (q + 5) = 0 := no101001 q (by omega) hq_ev hq1 hq2 hq3 hq4
      rcases ev_eq_zero_or_one a (q + 6) with hq6 | hq6
      · have hb_q3 : b (q + 3) = b k + 3 := by
          have s0 := b_step_ev hb q
          have s1 := b_step_ev hb (q + 1)
          have s2 := b_step_ev hb (q + 2)
          rw [hq_ev] at s0; rw [hq1] at s1; rw [hq2] at s2
          rw [show q + 1 + 1 = q + 2 by omega] at s1
          rw [show q + 2 + 1 = q + 3 by omega] at s2
          omega
        match exists_least_of_exists (fun d => ev a (q + 3 + d) = 1) (exists_even_ge h0 ha (q + 3)) with
        | ⟨d, hd1, hdmin⟩ =>
          have hodd : ∀ j < d, ev a (q + 3 + j) = 0 := by
            intro j hj
            rcases ev_eq_zero_or_one a (q + 3 + j) with hz | ho
            · exact hz
            · exact False.elim (hdmin j hj ho)
          have hd4 : 4 ≤ d := by
            by_cases h0d : d = 0
            · subst h0d; simp at hd1; omega
            · by_cases h1d : d = 1
              · subst h1d; simp [show q + 3 + 1 = q + 4 by omega] at hd1; omega
              · by_cases h2d : d = 2
                · subst h2d; simp [show q + 3 + 2 = q + 5 by omega] at hd1; omega
                · by_cases h3d : d = 3
                  · subst h3d; simp [show q + 3 + 3 = q + 6 by omega] at hd1; omega
                  · omega
          have hbd := b_after_odd_run hb (q + 3) d hodd
          exact ⟨q + 3 + d, by omega, hd1, by omega⟩
      · have hb_q6 : b (q + 6) = b k := by
          have s0 := b_step_ev hb q
          have s1 := b_step_ev hb (q + 1)
          have s2 := b_step_ev hb (q + 2)
          have s3 := b_step_ev hb (q + 3)
          have s4 := b_step_ev hb (q + 4)
          have s5 := b_step_ev hb (q + 5)
          rw [hq_ev] at s0; rw [hq1] at s1; rw [hq2] at s2
          rw [hq3] at s3; rw [hq4] at s4; rw [hq5] at s5
          rw [show q + 1 + 1 = q + 2 by omega] at s1
          rw [show q + 2 + 1 = q + 3 by omega] at s2
          rw [show q + 3 + 1 = q + 4 by omega] at s3
          rw [show q + 4 + 1 = q + 5 by omega] at s4
          rw [show q + 5 + 1 = q + 6 by omega] at s5
          omega
        match exists_least_of_exists
            (fun m' => ¬ (ev a (q + 6 + 3 * m') = 1 ∧ ev a (q + 6 + 3 * m' + 1) = 0 ∧
                          ev a (q + 6 + 3 * m' + 2) = 0 ∧ ev a (q + 6 + 3 * m' + 3) = 1))
            (exists_break_100 h0 ha (q + 6)) with
        | ⟨m', hm'_break, hm'_min⟩ =>
          have hchain' : ∀ j < m', ev a (q + 6 + 3 * j) = 1 ∧ ev a (q + 6 + 3 * j + 1) = 0 ∧
              ev a (q + 6 + 3 * j + 2) = 0 := by
            intro j hj
            have h := Classical.byContradiction (hm'_min j hj)
            exact ⟨h.1, h.2.1, h.2.2.1⟩
          let p := q + 6 + 3 * m'
          have hp_ev : ev a p = 1 := by
            cases m' with
            | zero => simpa [p] using hq6
            | succ m0 =>
              have h := Classical.byContradiction (hm'_min m0 (by omega))
              simpa [p, show q + 6 + 3 * (m0 + 1) = q + 6 + 3 * m0 + 3 by omega] using h.2.2.2
          have hbp : b p = b k := by
            rw [b_after_100_chain hb (q + 6) m' hchain', hb_q6]
          have hp1 : ev a (p + 1) = 0 := no11 p (by omega) hp_ev
          have hp2 : ev a (p + 2) = 0 := by
            rcases ev_eq_zero_or_one a (p + 2) with hz | ho
            · exact hz
            · have hex := word_101000_chain_exceeds_805_1539 hq_ev hq1 hq2 hq3 hq4 hq5 hchain' hp_ev hp1 ho
              have hc := hcap q (by omega) (3 * m' + 9) (by omega)
              omega
          have hp3 : ev a (p + 3) = 0 := by
            rcases ev_eq_zero_or_one a (p + 3) with hz | ho
            · exact hz
            · exact False.elim (hm'_break ⟨hp_ev, hp1, hp2, ho⟩)
          exact jump_from_1000 p (by omega) hbp hp_ev hp1 hp2 hp3

/-- Sharp Mahler Z-Number Barrier (`805/1539 ≈ 0.523067 > 1/2`):
    For ANY positive integer seed `a 0 ≥ 2`, if `b` is bounded below (in particular if
    Antihydra `∀ n, b n ≥ 0` holds), then for EVERY `N₀` there exist `n ≥ N₀` and `L ≥ 2`
    with `1539 * R_L(n) > 805 * 3^L` (equivalently `limsup r_n ≥ 805/1539 > 1/2`). -/
private theorem mahler_z_number_barrier_805_1539 {a : Nat → Nat} {b : Nat → Int}
    (h0 : 2 ≤ a 0) (ha : ∀ n, a (n + 1) = 3 * a n / 2)
    (hb : ∀ n, b (n + 1) = if a n % 2 = 0 then b n + 2 else b n - 1)
    (hbdd : ∃ C : Int, ∀ n, C ≤ b n) :
    ∀ N₀ : Nat, ∃ n ≥ N₀, ∃ L ≥ 2, 805 * 3 ^ L < 1539 * mahlerNum a L n := by
  intro N₀
  apply Classical.byContradiction
  intro hno
  have hcap : ∀ n ≥ N₀, ∀ L ≥ 2, 1539 * mahlerNum a L n ≤ 805 * 3 ^ L := by
    intro n hn L hL
    apply Classical.byContradiction
    intro hgt
    exact hno ⟨n, hn, L, hL, by omega⟩
  match hbdd with
  | ⟨C, hC⟩ =>
    match exists_even_ge h0 ha N₀ with
    | ⟨d0, hd0⟩ =>
      have iter : ∀ s : Nat, ∃ k, N₀ ≤ k ∧ ev a k = 1 ∧ b k ≤ b (N₀ + d0) - (s : Int) := by
        intro s
        induction s with
        | zero => exact ⟨N₀ + d0, by omega, hd0, by omega⟩
        | succ s ih =>
          match ih with
          | ⟨k, hkN, hke, hbk⟩ =>
            match exists_strict_b_drop h0 ha hb hcap hkN hke with
            | ⟨k', hkk', hk'e, hbk'⟩ =>
              exact ⟨k', by omega, hk'e, by omega⟩
      let steps : Nat := (b (N₀ + d0) - C + 1).toNat
      match iter steps with
      | ⟨k, _, _, hbk⟩ =>
        have hCk := hC k
        omega

/- ### Inline `List.sum` bridges for public theorem and reduction signatures -/

private theorem list_sum_append_nat (l₁ l₂ : List Nat) :
    (l₁ ++ l₂).sum = l₁.sum + l₂.sum := by
  induction l₁ with
  | nil => simp only [List.nil_append, List.sum_nil, Nat.zero_add]
  | cons x xs ih =>
    simp only [List.cons_append, List.sum_cons, ih, Nat.add_assoc]

private theorem list_sum_range_succ (n : Nat) (f : Nat → Nat) :
    ((List.range (n + 1)).map f).sum = ((List.range n).map f).sum + f n := by
  rw [List.range_succ, List.map_append, list_sum_append_nat,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]

private theorem list_sum_range_congr (n : Nat) (f g : Nat → Nat)
    (h : ∀ j, j < n → f j = g j) :
    ((List.range n).map f).sum = ((List.range n).map g).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [list_sum_range_succ, list_sum_range_succ,
        ih (fun j hj => h j (by omega)), h n (by omega)]

private theorem list_sum_range_mul_right (n c : Nat) (f : Nat → Nat) :
    ((List.range n).map (fun j => f j * c)).sum = ((List.range n).map f).sum * c := by
  induction n with
  | zero => simp only [List.range_zero, List.map_nil, List.sum_nil, Nat.zero_mul]
  | succ n ih =>
    rw [list_sum_range_succ, list_sum_range_succ, ih, Nat.add_mul]

private theorem mahlerNum_eq_list_sum (a : Nat → Nat) : ∀ L n : Nat,
    mahlerNum a L n =
      ((List.range L).map (fun j =>
        (if a (n + j) % 2 = 0 then 1 else 0) * 2 ^ j * 3 ^ (L - 1 - j))).sum
  | 0, _ => rfl
  | L + 1, n => by
    rw [mahlerNum, mahlerNum_eq_list_sum a L n, list_sum_range_succ]
    have hsub0 : L + 1 - 1 - L = 0 := by omega
    rw [hsub0, Nat.pow_zero, Nat.mul_one]
    have hcongr :
        ((List.range L).map (fun j =>
          (if a (n + j) % 2 = 0 then 1 else 0) * 2 ^ j * 3 ^ (L + 1 - 1 - j))).sum =
        ((List.range L).map (fun j =>
          ((if a (n + j) % 2 = 0 then 1 else 0) * 2 ^ j * 3 ^ (L - 1 - j)) * 3)).sum := by
      apply list_sum_range_congr
      intro j hj
      have hsub : L + 1 - 1 - j = (L - 1 - j) + 1 := by omega
      rw [hsub, Nat.pow_succ]; ac_rfl
    rw [hcongr, list_sum_range_mul_right, Nat.mul_comm _ 3]
    rfl

private theorem sumNat_W3_eq_list_sum (a : Nat → Nat) : ∀ N : Nat,
    sumNat (mahlerExactWeight a 3) N =
      ((List.range N).map (fun i =>
        (if a i % 2 = 0 then 9 else 0) + (if a (i + 1) % 2 = 0 then 6 else 0) +
        (if a (i + 2) % 2 = 0 then 4 else 0) + (if a (i + 3) % 2 = 0 then 8 else 0))).sum
  | 0 => rfl
  | N + 1 => by
    rw [sumNat, sumNat_W3_eq_list_sum a N, list_sum_range_succ]
    congr 1
    by_cases h0 : a N % 2 = 0 <;> by_cases h1 : a (N + 1) % 2 = 0 <;>
      by_cases h2 : a (N + 2) % 2 = 0 <;> by_cases h3 : a (N + 3) % 2 = 0 <;>
      simp [mahlerExactWeight, mahlerNum, ev, h0, h1, h2, h3]

/-- **Public Theorem 2 (Sharp Mahler Z-Number Barrier `805 / 1539 > 1 / 2`)**:
Proving Antihydra (`∀ n, b n ≥ 0`) strictly implies infinitely many `(n, L)` with
`1539 * R_L(n) > 805 * 3^L` (equivalently `limsup r_n ≥ 805 / 1539 > 1 / 2`, beating Mahler's
Z-number threshold). -/
theorem antihydra_implies_mahler_barrier_805_1539
    (a : ℕ → ℕ) (b : ℕ → ℤ)
    (a0 : a 0 = 8) (ha : ∀ n, a (n + 1) = (3 * a n) / 2)
    (hb : ∀ n, b (n + 1) = if a n % 2 = 0 then b n + 2 else b n - 1)
    (hanti : ∀ n, b n ≥ 0) :
    ∀ N₀ : ℕ, ∃ n ≥ N₀, ∃ L ≥ 2,
      805 * 3 ^ L <
        1539 * ((List.range L).map (fun j =>
          (if a (n + j) % 2 = 0 then 1 else 0) * 2 ^ j * 3 ^ (L - 1 - j))).sum := by
  intro N₀
  obtain ⟨n, hn, L, hL, hgt⟩ := mahler_z_number_barrier_805_1539 (by omega) ha hb ⟨0, hanti⟩ N₀
  rw [mahlerNum_eq_list_sum a L n] at hgt
  exact ⟨n, hn, L, hL, hgt⟩

/-- **Public Theorem 3 (Zero-Inflation 4-Bit Convex Mahler Reduction `M = 3`)**:
If the cumulative 4-bit convex Mahler weight `W_3(i) = 9 e_i + 6 e_{i+1} + 4 e_{i+2} + 8 e_{i+3}`
satisfies `9 * N ≤ ∑_{i < N} W_3(i)` for every `N`, then `b n ≥ 0` for all `n`. -/
theorem antihydra_from_mahler_exact_M3
    (a : ℕ → ℕ) (b : ℕ → ℤ)
    (a0 : a 0 = 8) (ha : ∀ n, a (n + 1) = (3 * a n) / 2)
    (b0 : b 0 = 0) (hb : ∀ n, b (n + 1) = if a n % 2 = 0 then b n + 2 else b n - 1)
    (hW3 : ∀ N : ℕ, 9 * N ≤ ((List.range N).map (fun i =>
      (if a i % 2 = 0 then 9 else 0) + (if a (i + 1) % 2 = 0 then 6 else 0) +
      (if a (i + 2) % 2 = 0 then 4 else 0) + (if a (i + 3) % 2 = 0 then 8 else 0))).sum) :
    ∀ n : ℕ, b n ≥ 0 := by
  intro N
  have hid := mahler_exact_balance_identity b0 hb 3 N
  have hR0 := antihydra_R3_zero a0 ha
  have hRN := mahlerNum_le a 3 N
  have hW : 9 * N ≤ sumNat (mahlerExactWeight a 3) N := by
    rw [sumNat_W3_eq_list_sum a N]
    exact hW3 N
  have h33 : (3 ^ 3 : Nat) = 27 := by decide
  have h23 : (2 ^ 3 : Nat) = 8 := by decide
  rw [hR0, h33] at hid
  rw [h33, h23] at hRN
  omega

/-- Initial range (`N ≤ 100000`) of the 4-bit convex Mahler weight bound. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℕ), a 0 = 8 → (∀ n, a (n + 1) = (3 * a n) / 2) →
    ∀ N : ℕ, N ≤ 100000 →
      9 * N ≤ ((List.range N).map (fun i =>
        (if a i % 2 = 0 then 9 else 0) + (if a (i + 1) % 2 = 0 then 6 else 0) +
        (if a (i + 2) % 2 = 0 then 4 else 0) + (if a (i + 3) % 2 = 0 then 8 else 0))).sum

/-- Asymptotic range (`100000 < N`) of the 4-bit convex Mahler weight bound. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ), a 0 = 8 → (∀ n, a (n + 1) = (3 * a n) / 2) →
    ∀ N : ℕ, 100000 < N →
      9 * N ≤ ((List.range N).map (fun i =>
        (if a i % 2 = 0 then 9 else 0) + (if a (i + 1) % 2 = 0 then 6 else 0) +
        (if a (i + 2) % 2 = 0 then 4 else 0) + (if a (i + 3) % 2 = 0 then 8 else 0))).sum

theorem main : H1 → H2 → type_of% @BeaverMathOlympiad.beaver_math_olympiad_problem_2_antihydra := by
  intro h1 h2 a b a_ini a_rec b_ini b_rec
  apply antihydra_from_mahler_exact_M3 a b a_ini a_rec b_ini b_rec
  intro N
  by_cases hN : N ≤ 100000
  · exact h1 a a_ini a_rec N hN
  · exact h2 a a_ini a_rec N (by omega)

end OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R3
