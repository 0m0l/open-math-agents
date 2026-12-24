import OMAReductions.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R3

/-
# Antihydra (BMO#2): Breaking the `3 / 2` Barrier, Universal Kummer-Carry Divisor Theorem, and Pure Syracuse Reduction (`R3.H2.R1`)

This reduction reduces the sole remaining open leaf `R3.H2` (`100000 < N`) of merged reduction `R3`
directly to the pure Diophantine even-return Syracuse odd-cofactor recurrence:
`2 ^ (d (k + 1)) * u (k + 1) = 3 ^ (d k) * u k + 1`, `u k % 2 = 1`, `(d 0, u 0) = (1, 11)`.

In addition to `H1`, `H2`, and `main`, this file proves three self-contained public theorems with
zero custom definitions in their signatures:
1. `antihydra_beats_three_halves_barrier`: using an 8-interval asymmetric 2-adic Catalan-Pair Pade
   engine (`3^2 - 2^3 = 1`), proves `2 ^ E(n) * (n + 1) <= 100000000 * 3 ^ E(n)` for all `n`,
   giving `E(n) >= log_{3/2}(n) - O(1) ~ 2.46630 * ln(n)` (+13.6% past `log_2(3)` and +11.5% past
   `R3`'s `11 / 7` bound).
2. `pade_universal_kummer_carry_divisor`: proves for all `q < s`, `p`, prime `l`, and `m >= 1`
   that `(s - q - 1) % l^m + p % l^m + q % l^m >= 2 * l^m - 1` forces `l` to divide every
   polynomial coefficient of both Pade polynomials `P_{s,p,q}` and `Q_{s,p,q}`.
3. `antihydra_syracuse_cofactor_recurrence`: proves existence of the exact Syracuse even-return
   sequences `(n_k, d_k, u_k)` satisfying `2^(d (k+1)) * u (k+1) = 3^(d k) * u k + 1` and the
   exact two-sided height sandwich `21 * 3^(n k) <= 2^(n (k+1)) * u k < 24 * 3^(n k)`.
-/

namespace OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R3_H2_R1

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

/- ### Section 6: Universal Asymmetric 2-adic Catalan-Pade Engine and Breaking the `3 / 2` Barrier -/

private theorem bound_P_universal (s p q u v : Nat) (hq : q < s) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    (padeP s p q (-8)).natAbs * (u ^ p * v ^ (s - q) * (7 * u + 8 * v) ^ q) ≤
    (p + 1) * v * (8 ^ (p + q) * (u + v) ^ (p + s)) := by
  unfold padeP
  have hterm : ∀ j, j < p + 1 →
      ((((padeBinom (s - q - 1 + j) j * padeBinom (p + q - j) q : Nat) : Int) * (-8 : Int) ^ j).natAbs) *
        (u ^ p * v ^ (s - q) * (7 * u + 8 * v) ^ q) ≤
      v * (8 ^ (p + q) * (u + v) ^ (p + s)) := by
    intro j hj
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]
    have h8 : ((-8 : Int).natAbs) = 8 := rfl
    rw [h8]
    have hb1 : padeBinom (s - q - 1 + j) j * u ^ j * v ^ (s - q - 1) ≤ (u + v) ^ (s - q - 1 + j) := by
      have h := padeBinom_term_le (s - q - 1 + j) j u v (by omega)
      have hsub : s - q - 1 + j - j = s - q - 1 := by omega
      rw [hsub] at h; exact h
    have hb2 : padeBinom (p + q - j) q * (7 * u + 8 * v) ^ q * u ^ (p - j) ≤
        (8 * (u + v)) ^ (p + q - j) := by
      have h := padeBinom_term_le (p + q - j) q (7 * u + 8 * v) u (by omega)
      have hsub : p + q - j - q = p - j := by omega
      have hadd : (7 * u + 8 * v) + u = 8 * (u + v) := by omega
      rw [hsub, hadd] at h; exact h
    have hmul :
        (padeBinom (s - q - 1 + j) j * u ^ j * v ^ (s - q - 1)) *
        (padeBinom (p + q - j) q * (7 * u + 8 * v) ^ q * u ^ (p - j)) ≤
        (u + v) ^ (s - q - 1 + j) * (8 * (u + v)) ^ (p + q - j) :=
      Nat.mul_le_mul hb1 hb2
    have hmul2 :
        (padeBinom (s - q - 1 + j) j * u ^ j * v ^ (s - q - 1)) *
        (padeBinom (p + q - j) q * (7 * u + 8 * v) ^ q * u ^ (p - j)) * (8 ^ j * v) ≤
        (u + v) ^ (s - q - 1 + j) * (8 * (u + v)) ^ (p + q - j) * (8 ^ j * v) :=
      Nat.mul_le_mul_right _ hmul
    have hL :
        (padeBinom (s - q - 1 + j) j * u ^ j * v ^ (s - q - 1)) *
        (padeBinom (p + q - j) q * (7 * u + 8 * v) ^ q * u ^ (p - j)) * (8 ^ j * v) =
        padeBinom (s - q - 1 + j) j * padeBinom (p + q - j) q * 8 ^ j *
        (u ^ p * v ^ (s - q) * (7 * u + 8 * v) ^ q) := by
      have hu_exp : u ^ j * u ^ (p - j) = u ^ p := by
        rw [← Nat.pow_add, show j + (p - j) = p by omega]
      have hv_exp : v ^ (s - q - 1) * v = v ^ (s - q) := by
        conv_rhs => rw [show s - q = (s - q - 1) + 1 by omega, Nat.pow_succ]
      calc (padeBinom (s - q - 1 + j) j * u ^ j * v ^ (s - q - 1)) *
            (padeBinom (p + q - j) q * (7 * u + 8 * v) ^ q * u ^ (p - j)) * (8 ^ j * v)
          = padeBinom (s - q - 1 + j) j * padeBinom (p + q - j) q * 8 ^ j *
            ((u ^ j * u ^ (p - j)) * (v ^ (s - q - 1) * v) * (7 * u + 8 * v) ^ q) := by ac_rfl
        _ = padeBinom (s - q - 1 + j) j * padeBinom (p + q - j) q * 8 ^ j *
            (u ^ p * v ^ (s - q) * (7 * u + 8 * v) ^ q) := by rw [hu_exp, hv_exp]
    have hR :
        (u + v) ^ (s - q - 1 + j) * (8 * (u + v)) ^ (p + q - j) * (8 ^ j * v) ≤
        v * (8 ^ (p + q) * (u + v) ^ (p + s)) := by
      rw [Nat.mul_pow]
      have h8_exp : 8 ^ (p + q - j) * 8 ^ j = 8 ^ (p + q) := by
        rw [← Nat.pow_add, show p + q - j + j = p + q by omega]
      have huv_exp : (u + v) ^ (s - q - 1 + j) * (u + v) ^ (p + q - j) = (u + v) ^ (p + s - 1) := by
        rw [← Nat.pow_add, show (s - q - 1 + j) + (p + q - j) = p + s - 1 by omega]
      have hstep : (u + v) ^ (p + s - 1) ≤ (u + v) ^ (p + s) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      calc (u + v) ^ (s - q - 1 + j) * (8 ^ (p + q - j) * (u + v) ^ (p + q - j)) * (8 ^ j * v)
          = v * ((8 ^ (p + q - j) * 8 ^ j) * ((u + v) ^ (s - q - 1 + j) * (u + v) ^ (p + q - j))) := by ac_rfl
        _ = v * (8 ^ (p + q) * (u + v) ^ (p + s - 1)) := by rw [h8_exp, huv_exp]
        _ ≤ v * (8 ^ (p + q) * (u + v) ^ (p + s)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hstep)
    rw [hL] at hmul2
    exact Nat.le_trans hmul2 hR
  have hsum := sumRange_natAbs_le (p + 1)
    (fun j => ((padeBinom (s - q - 1 + j) j * padeBinom (p + q - j) q : Nat) : Int) * (-8 : Int) ^ j *
      ((u ^ p * v ^ (s - q) * (7 * u + 8 * v) ^ q : Nat) : Int))
    (v * (8 ^ (p + q) * (u + v) ^ (p + s)))
    (fun j hj => by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact hterm j hj)
  rw [sumRange_mul_right, Int.natAbs_mul, Int.natAbs_natCast] at hsum
  calc (sumRange (p + 1) fun j =>
          ↑(padeBinom (s - q - 1 + j) j * padeBinom (p + q - j) q) * (-8 : Int) ^ j).natAbs *
        (u ^ p * v ^ (s - q) * (7 * u + 8 * v) ^ q)
      ≤ (p + 1) * (v * (8 ^ (p + q) * (u + v) ^ (p + s))) := hsum
    _ = (p + 1) * v * (8 ^ (p + q) * (u + v) ^ (p + s)) := by ac_rfl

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

private theorem pade_2adic_general_split
    (A B S r δ u d2 u2 uP vP wQ : Nat)
    (hB : B < S) (hr : 1 ≤ r) (hδ : δ < 2 * S)
    (huP : 1 ≤ uP) (hvP : 1 ≤ vP) (hwQ : 1 ≤ wQ)
    (heq : 2 ^ d2 * u2 = 3 ^ (2 * S * r + δ) * u + 1) :
    let M := min d2 (3 * (A + B) * r + 3)
    let PP_num := 8 ^ (A + B) * (uP + vP) ^ (A + S)
    let PP_den := uP ^ A * vP ^ (S - B) * (7 * uP + 8 * vP) ^ B
    let QQ_num := (wQ + 9) ^ (S + A)
    let QQ_den := wQ ^ A * (wQ + 1) ^ (S - B)
    (2 ^ M * PP_den ^ r ≤ 16 * vP * (uP + vP) * (A + 2) * r * PP_num ^ r) ∨
    (2 ^ M * QQ_den ^ r ≤ 2 * (B + 1) * (wQ + 9) * 3 ^ (2 * S) * r * u * QQ_num ^ r) := by
  intro M PP_num PP_den QQ_num QQ_den
  have hq : B * r < S * r := Nat.mul_lt_mul_of_pos_right hB (by omega)
  have hnz := pade_linear_form_nonzero (S * r) (A * r) (B * r) hq (-8)
    (1 : Int) ((3 ^ δ * u : Nat) : Int) (by decide) (by omega)
  have hex : ∃ t ≤ 1, 1 * padeP (S * r) (A * r + t) (B * r) (-8) +
      ((3 ^ δ * u : Nat) : Int) * padeQ (S * r) (A * r + t) (B * r) (-8) ≠ 0 := by
    rcases hnz with h0 | h1
    · exact ⟨0, by omega, h0⟩
    · exact ⟨1, by omega, h1⟩
  obtain ⟨t, ht, hne⟩ := hex
  have hdiv_pade := catalan_2adic_divisibility (S * r) (A * r + t) (B * r) hq
  have hM_le_pade : M ≤ 3 * ((A * r + t) + B * r + 1) := by
    have : M ≤ 3 * (A + B) * r + 3 := Nat.min_le_right _ _
    have hmul : 3 * (A + B) * r = 3 * (A * r + B * r) := by ring
    omega
  have hM_le_d2 : M ≤ d2 := Nat.min_le_left _ _
  have hpow_le : ∀ (a b : Nat), a ≤ b → ((2 : Int) ^ a) ∣ ((2 : Int) ^ b) := by
    intro a b hab
    refine ⟨(2 : Int) ^ (b - a), ?_⟩
    rw [← Int.pow_add, show a + (b - a) = b by omega]
  have hdiv1 : ((2 : Int) ^ M) ∣ (padeP (S * r) (A * r + t) (B * r) (-8) * (9 : Int) ^ (S * r) -
      padeQ (S * r) (A * r + t) (B * r) (-8)) :=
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
  set P := padeP (S * r) (A * r + t) (B * r) (-8)
  set Q := padeQ (S * r) (A * r + t) (B * r) (-8)
  set c := ((3 ^ δ * u : Nat) : Int)
  have hdivL : ((2 : Int) ^ M) ∣ (1 * P + c * Q) := by
    have hlin : 1 * P + c * Q = P * ((9 : Int) ^ (S * r) * c + 1) - c * (P * (9 : Int) ^ (S * r) - Q) := by
      ring
    rw [hlin]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_right hdiv2) (Int.dvd_mul_of_dvd_right hdiv1)
  have hnat_div : (2 ^ M) ∣ (1 * P + c * Q).natAbs := by
    obtain ⟨k, hk⟩ := hdivL
    refine ⟨k.natAbs, ?_⟩
    rw [hk, Int.natAbs_mul, Int.natAbs_pow]
    rfl
  have hpos : 0 < (1 * P + c * Q).natAbs := Int.natAbs_pos.mpr hne
  have h2M_le : 2 ^ M ≤ (1 * P + c * Q).natAbs := Nat.le_of_dvd hpos hnat_div
  have htri : (1 * P + c * Q).natAbs ≤ P.natAbs + (3 ^ δ * u) * Q.natAbs := by
    calc (1 * P + c * Q).natAbs ≤ (1 * P).natAbs + (c * Q).natAbs := Int.natAbs_add_le _ _
      _ = P.natAbs + (3 ^ δ * u) * Q.natAbs := by
        rw [Int.one_mul, Int.natAbs_mul, Int.natAbs_natCast]
  have h3d : 3 ^ δ ≤ 3 ^ (2 * S) := Nat.pow_le_pow_right (by decide) (by omega)
  have hsum_le : 2 ^ M ≤ P.natAbs + 3 ^ (2 * S) * u * Q.natAbs := by
    have hmul : (3 ^ δ * u) * Q.natAbs ≤ 3 ^ (2 * S) * u * Q.natAbs :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3d)
    omega
  by_cases hbr : 2 ^ M ≤ 2 * P.natAbs
  · left
    have hP := bound_P_universal (S * r) (A * r + t) (B * r) uP vP hq huP hvP
    have hden_eq : PP_den ^ r = uP ^ (A * r) * vP ^ (S * r - B * r) * (7 * uP + 8 * vP) ^ (B * r) := by
      dsimp [PP_den]
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
          Nat.mul_sub_right_distrib]
    have hnum_eq : PP_num ^ r = 8 ^ (A * r + B * r) * (uP + vP) ^ (A * r + S * r) := by
      dsimp [PP_num]
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.add_mul, Nat.add_mul]
    have hden_le : PP_den ^ r ≤ uP ^ (A * r + t) * vP ^ (S * r - B * r) * (7 * uP + 8 * vP) ^ (B * r) := by
      rw [hden_eq]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right huP (by omega)))
    have hnum_le : 8 ^ (A * r + t + B * r) * (uP + vP) ^ (A * r + t + S * r) ≤
        8 * (uP + vP) * PP_num ^ r := by
      rw [hnum_eq]
      have h8t : 8 ^ (A * r + t + B * r) ≤ 8 * 8 ^ (A * r + B * r) := by
        rw [show 8 * 8 ^ (A * r + B * r) = 8 ^ (A * r + B * r + 1) by rw [Nat.pow_succ, Nat.mul_comm]]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have huvt : (uP + vP) ^ (A * r + t + S * r) ≤ (uP + vP) * (uP + vP) ^ (A * r + S * r) := by
        rw [show (uP + vP) * (uP + vP) ^ (A * r + S * r) = (uP + vP) ^ (A * r + S * r + 1) by
          rw [Nat.pow_succ, Nat.mul_comm]]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      calc 8 ^ (A * r + t + B * r) * (uP + vP) ^ (A * r + t + S * r)
          ≤ (8 * 8 ^ (A * r + B * r)) * ((uP + vP) * (uP + vP) ^ (A * r + S * r)) :=
            Nat.mul_le_mul h8t huvt
        _ = 8 * (uP + vP) * (8 ^ (A * r + B * r) * (uP + vP) ^ (A * r + S * r)) := by ac_rfl
    have hlin : A * r + t + 1 ≤ (A + 2) * r := by
      have : (A + 2) * r = A * r + 2 * r := Nat.add_mul A 2 r
      omega
    calc 2 ^ M * PP_den ^ r
        ≤ (2 * P.natAbs) * PP_den ^ r := Nat.mul_le_mul_right _ hbr
      _ = 2 * (P.natAbs * PP_den ^ r) := by ac_rfl
      _ ≤ 2 * (P.natAbs * (uP ^ (A * r + t) * vP ^ (S * r - B * r) * (7 * uP + 8 * vP) ^ (B * r))) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hden_le)
      _ ≤ 2 * ((A * r + t + 1) * vP * (8 ^ (A * r + t + B * r) * (uP + vP) ^ (A * r + t + S * r))) :=
          Nat.mul_le_mul_left 2 hP
      _ ≤ 2 * (((A + 2) * r) * vP * (8 * (uP + vP) * PP_num ^ r)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul_right vP hlin) hnum_le)
      _ = 16 * vP * (uP + vP) * (A + 2) * r * PP_num ^ r := by ring
  · right
    have hbr2 : 2 ^ M ≤ 2 * 3 ^ (2 * S) * u * Q.natAbs := by
      have : 2 ^ M ≤ 2 * (3 ^ (2 * S) * u * Q.natAbs) := by omega
      simpa [Nat.mul_assoc] using this
    have hQ := bound_Q_universal (S * r) (A * r + t) (B * r) wQ hq
    have hden_eq : QQ_den ^ r = wQ ^ (A * r) * (wQ + 1) ^ (S * r - B * r) := by
      dsimp [QQ_den]
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_sub_right_distrib]
    have hnum_eq : QQ_num ^ r = (wQ + 9) ^ (S * r + A * r) := by
      dsimp [QQ_num]
      rw [← Nat.pow_mul, Nat.add_mul]
    have hden_le : QQ_den ^ r ≤ wQ ^ (A * r + t) * (wQ + 1) ^ (S * r - B * r) := by
      rw [hden_eq]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hwQ (by omega))
    have hnum_le : (wQ + 9) ^ (S * r + (A * r + t)) ≤ (wQ + 9) * QQ_num ^ r := by
      rw [hnum_eq, show (wQ + 9) * (wQ + 9) ^ (S * r + A * r) = (wQ + 9) ^ (S * r + A * r + 1) by
        rw [Nat.pow_succ, Nat.mul_comm]]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hlin : B * r + 1 ≤ (B + 1) * r := by
      have : (B + 1) * r = B * r + r := by rw [Nat.add_mul, Nat.one_mul]
      omega
    calc 2 ^ M * QQ_den ^ r
        ≤ (2 * 3 ^ (2 * S) * u * Q.natAbs) * QQ_den ^ r := Nat.mul_le_mul_right _ hbr2
      _ = 2 * 3 ^ (2 * S) * u * (Q.natAbs * QQ_den ^ r) := by ac_rfl
      _ ≤ 2 * 3 ^ (2 * S) * u * (Q.natAbs * (wQ ^ (A * r + t) * (wQ + 1) ^ (S * r - B * r))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hden_le)
      _ ≤ 2 * 3 ^ (2 * S) * u * ((B * r + 1) * (wQ + 9) ^ (S * r + (A * r + t))) :=
          Nat.mul_le_mul_left _ hQ
      _ ≤ 2 * 3 ^ (2 * S) * u * (((B + 1) * r) * ((wQ + 9) * QQ_num ^ r)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hlin hnum_le)
      _ = 2 * (B + 1) * (wQ + 9) * 3 ^ (2 * S) * r * u * QQ_num ^ r := by ac_rfl

private theorem pow2_gt_lin_from (C T₀ : Nat) (hbase : C * (T₀ + 1) < 2 ^ T₀) :
    ∀ t : Nat, T₀ ≤ t → C * (t + 1) < 2 ^ t := by
  intro t ht
  induction t with
  | zero =>
    have h0 : T₀ = 0 := by omega
    subst h0; exact hbase
  | succ t ih =>
    by_cases hlt : T₀ ≤ t
    · have h1 := ih hlt
      have h2 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
      have h3 : C * (t + 1 + 1) ≤ 2 * (C * (t + 1)) := by
        have : t + 1 + 1 ≤ 2 * (t + 1) := by omega
        calc C * (t + 1 + 1) ≤ C * (2 * (t + 1)) := Nat.mul_le_mul_left C this
          _ = 2 * (C * (t + 1)) := by ac_rfl
      rw [h2]
      omega
    · have heq : T₀ = t + 1 := by omega
      subst heq; exact hbase

private theorem pow21_15 : 2 * 20 ^ 15 ≤ 21 ^ 15 := by decide

private theorem pow_absorb_21_20 (A B K e T₀ r : Nat)
    (hBpos : 0 < B) (he : 1 ≤ e)
    (hratio : 21 * B ≤ 20 * A)
    (hbase : K * (15 * e) * (T₀ + 1) < 2 ^ T₀)
    (hr : 15 * e * T₀ ≤ r)
    (hineq : A ^ r ≤ (K * r) ^ e * B ^ r) : False := by
  have h1 : (21 * B) ^ r ≤ (20 * A) ^ r := Nat.pow_le_pow_left hratio r
  rw [Nat.mul_pow, Nat.mul_pow] at h1
  have h2 : 21 ^ r * B ^ r ≤ 20 ^ r * ((K * r) ^ e * B ^ r) :=
    Nat.le_trans h1 (Nat.mul_le_mul_left (20 ^ r) hineq)
  have hBpow : 0 < B ^ r := Nat.pow_pos hBpos
  have h3 : 21 ^ r ≤ 20 ^ r * (K * r) ^ e := by
    have : 21 ^ r * B ^ r ≤ (20 ^ r * (K * r) ^ e) * B ^ r := by
      simpa [Nat.mul_assoc] using h2
    exact Nat.le_of_mul_le_mul_right this hBpow
  set t := r / (15 * e)
  have ht : T₀ ≤ t := by
    dsimp [t]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hr)
  have hmul_le : 15 * (e * t) ≤ r := by
    have : (15 * e) * t ≤ r := Nat.mul_div_le r (15 * e)
    simpa [Nat.mul_assoc] using this
  have h21_ge : 2 ^ (e * t) * 20 ^ r ≤ 21 ^ r := by
    have hstep1 : (2 * 20 ^ 15) ^ (e * t) ≤ (21 ^ 15) ^ (e * t) :=
      Nat.pow_le_pow_left pow21_15 (e * t)
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hstep1
    have hrem : 20 ^ (r - 15 * (e * t)) ≤ 21 ^ (r - 15 * (e * t)) :=
      Nat.pow_le_pow_left (by decide) _
    have hcomb := Nat.mul_le_mul hstep1 hrem
    have he20 : 20 ^ (15 * (e * t)) * 20 ^ (r - 15 * (e * t)) = 20 ^ r := by
      rw [← Nat.pow_add, show 15 * (e * t) + (r - 15 * (e * t)) = r by omega]
    have he21 : 21 ^ (15 * (e * t)) * 21 ^ (r - 15 * (e * t)) = 21 ^ r := by
      rw [← Nat.pow_add, show 15 * (e * t) + (r - 15 * (e * t)) = r by omega]
    calc 2 ^ (e * t) * 20 ^ r
        = 2 ^ (e * t) * (20 ^ (15 * (e * t)) * 20 ^ (r - 15 * (e * t))) := by rw [he20]
      _ = 2 ^ (e * t) * 20 ^ (15 * (e * t)) * 20 ^ (r - 15 * (e * t)) := by ac_rfl
      _ ≤ 21 ^ (15 * (e * t)) * 21 ^ (r - 15 * (e * t)) := hcomb
      _ = 21 ^ r := he21
  have h4 : (2 ^ t) ^ e * 20 ^ r ≤ (K * r) ^ e * 20 ^ r := by
    rw [← Nat.pow_mul, Nat.mul_comm t e]
    calc 2 ^ (e * t) * 20 ^ r ≤ 21 ^ r := h21_ge
      _ ≤ 20 ^ r * (K * r) ^ e := h3
      _ = (K * r) ^ e * 20 ^ r := Nat.mul_comm _ _
  have h5 : (2 ^ t) ^ e ≤ (K * r) ^ e := Nat.le_of_mul_le_mul_right h4 (Nat.pow_pos (by decide))
  have hr_lt : r < 15 * e * (t + 1) := by
    dsimp [t]
    have hdiv := Nat.div_add_mod r (15 * e)
    have hmod := Nat.mod_lt r (by omega : 0 < 15 * e)
    have hdist : 15 * e * (r / (15 * e) + 1) = 15 * e * (r / (15 * e)) + 15 * e := by
      rw [Nat.mul_add, Nat.mul_one]
    omega
  have hKr_lt : K * r < 2 ^ t := by
    have hlin := pow2_gt_lin_from (K * (15 * e)) T₀ hbase t ht
    have hmul : K * r ≤ K * (15 * e * (t + 1)) := Nat.mul_le_mul_left K (Nat.le_of_lt hr_lt)
    have hassoc : K * (15 * e * (t + 1)) = K * (15 * e) * (t + 1) := by ac_rfl
    omega
  have hpow_lt : (K * r) ^ e < (2 ^ t) ^ e := Nat.pow_lt_pow_left hKr_lt (by omega)
  omega

private theorem pade_interval_step
    (ln ld hn hd A B S uP vP wQ T1 T2 T3 T4 k : Nat)
    (hln : 1 ≤ ln) (hhn : 1 ≤ hn) (hld : ld ≤ 2 * ln)
    (hB : B < S) (huP : 1 ≤ uP) (hvP : 1 ≤ vP) (hwQ : 1 ≤ wQ)
    (h5hd : 4 * hn < 5 * hd)
    (hlo : ln * evIdx k ≤ ld * gap k)
    (hhi : hd * gap k ≤ hn * evIdx k)
    (hr_big : 200000 ≤ gap k / (2 * S))
    (hc1 : 21 * (8 ^ (A + B) * (uP + vP) ^ (A + S)) ≤
           20 * (uP ^ A * vP ^ (S - B) * (7 * uP + 8 * vP) ^ B * 2 ^ (3 * (A + B))))
    (hc2 : 21 * (((wQ + 9) ^ (S + A)) ^ ln * 3 ^ (2 * S * ld)) ≤
           20 * ((wQ ^ A * (wQ + 1) ^ (S - B)) ^ ln * 2 ^ (3 * (A + B) * ln + 2 * S * (ld + ln))))
    (hc3 : 21 * ((8 ^ (A + B) * (uP + vP) ^ (A + S)) ^ (4 * hn)) ≤
           20 * ((uP ^ A * vP ^ (S - B) * (7 * uP + 8 * vP) ^ B) ^ (4 * hn) * 2 ^ (2 * S * (5 * hd - 4 * hn))))
    (hc4 : 21 * (81 ^ (2 * S * hd) * ((wQ + 9) ^ (S + A)) ^ (4 * hn)) ≤
           20 * (512 ^ (2 * S * hd) * (wQ ^ A * (wQ + 1) ^ (S - B)) ^ (4 * hn)))
    (ht1 : (16 * vP * (uP + vP) * (A + 2)) * (15 * 1) * (T1 + 1) < 2 ^ T1)
    (ht2 : (24 * (2 * (B + 1) * (wQ + 9) * 3 ^ (2 * S)) * 3 ^ (4 * S)) * (15 * ln) * (T2 + 1) < 2 ^ T2)
    (ht3 : (16 * vP * (uP + vP) * (A + 2)) * (15 * (4 * hn)) * (T3 + 1) < 2 ^ T3)
    (ht4 : (24 * (2 * (B + 1) * (wQ + 9) * 3 ^ (2 * S))) * (15 * (4 * hn)) * (T4 + 1) < 2 ^ T4)
    (hr1 : 15 * 1 * T1 ≤ 200000)
    (hr2 : 15 * ln * T2 ≤ 200000)
    (hr3 : 15 * (4 * hn) * T3 ≤ 200000)
    (hr4 : 15 * (4 * hn) * T4 ≤ 200000) :
    4 * evIdx (k + 2) ≤ 9 * evIdx k := by
  by_contra hbad
  have hgt : 9 * evIdx k < 4 * evIdx (k + 2) := by omega
  set r := gap k / (2 * S)
  set δ := gap k % (2 * S)
  have hr : 1 ≤ r := by omega
  have hSpos : 0 < 2 * S := by omega
  have hdk_eq : gap k = 2 * S * r + δ := (Nat.div_add_mod (gap k) (2 * S)).symm
  have hδ : δ < 2 * S := Nat.mod_lt (gap k) hSpos
  have hsyr := syracuse_eq k
  rw [hdk_eq] at hsyr
  have hsplit := pade_2adic_general_split A B S r δ (cof k) (gap (k + 1)) (cof (k + 1))
    uP vP wQ hB hr hδ huP hvP hwQ hsyr
  set M := min (gap (k + 1)) (3 * (A + B) * r + 3)
  set PP_num := 8 ^ (A + B) * (uP + vP) ^ (A + S)
  set PP_den := uP ^ A * vP ^ (S - B) * (7 * uP + 8 * vP) ^ B
  set QQ_num := (wQ + 9) ^ (S + A)
  set QQ_den := wQ ^ A * (wQ + 1) ^ (S - B)
  set KP := 16 * vP * (uP + vP) * (A + 2)
  set KQ := 2 * (B + 1) * (wQ + 9) * 3 ^ (2 * S)
  have hPP_pos : 0 < PP_num := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))
  have hQQ_pos : 0 < QQ_num := Nat.pow_pos (by omega)
  by_cases hMcase : gap (k + 1) ≤ 3 * (A + B) * r + 3
  · have hMeq : M = gap (k + 1) := Nat.min_eq_left hMcase
    rw [hMeq] at hsplit
    cases hsplit with
    | inl hP =>
      have hM_lb : 2 * S * (5 * hd - 4 * hn) * r ≤ 4 * hn * gap (k + 1) := by
        have hnk2 : evIdx (k + 2) = evIdx k + gap k + gap (k + 1) := by
          rw [evIdx_succ, evIdx_succ]
        have h4d2 : 5 * evIdx k < 4 * gap k + 4 * gap (k + 1) := by omega
        have hmul_hn : 5 * (hn * evIdx k) < 4 * hn * gap k + 4 * hn * gap (k + 1) := by
          have h1 : 5 * (hn * evIdx k) = hn * (5 * evIdx k) := by ac_rfl
          have h2 : 4 * hn * gap k + 4 * hn * gap (k + 1) = hn * (4 * gap k + 4 * gap (k + 1)) := by ring
          rw [h1, h2]
          exact Nat.mul_lt_mul_of_pos_left h4d2 (by omega)
        have h5hd_le : 5 * (hd * gap k) ≤ 5 * (hn * evIdx k) := Nat.mul_le_mul_left 5 hhi
        have hsub : (5 * hd - 4 * hn) * gap k ≤ 4 * hn * gap (k + 1) := by
          have hdist : (5 * hd - 4 * hn) * gap k + 4 * hn * gap k = 5 * hd * gap k := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt h5hd)]
          have h5eq : 5 * (hd * gap k) = 5 * hd * gap k := by ac_rfl
          omega
        have h2Sr : 2 * S * r ≤ gap k := by omega
        calc 2 * S * (5 * hd - 4 * hn) * r
            = (5 * hd - 4 * hn) * (2 * S * r) := by ac_rfl
          _ ≤ (5 * hd - 4 * hn) * gap k := Nat.mul_le_mul_left _ h2Sr
          _ ≤ 4 * hn * gap (k + 1) := hsub
      have hpowP := Nat.pow_le_pow_left hP (4 * hn)
      have hpowP' : 2 ^ (gap (k + 1) * (4 * hn)) * PP_den ^ (r * (4 * hn)) ≤
          (KP * r) ^ (4 * hn) * PP_num ^ (r * (4 * hn)) := by
        have h1 : (2 ^ gap (k + 1) * PP_den ^ r) ^ (4 * hn) =
            2 ^ (gap (k + 1) * (4 * hn)) * PP_den ^ (r * (4 * hn)) := by
          rw [Nat.mul_pow (2 ^ gap (k + 1)) (PP_den ^ r), ← Nat.pow_mul 2, ← Nat.pow_mul PP_den]
        have h2 : (KP * r * PP_num ^ r) ^ (4 * hn) =
            (KP * r) ^ (4 * hn) * PP_num ^ (r * (4 * hn)) := by
          rw [Nat.mul_pow (KP * r) (PP_num ^ r), ← Nat.pow_mul PP_num]
        rw [← h1, ← h2]
        exact hpowP
      have h2exp : (2 ^ (2 * S * (5 * hd - 4 * hn))) ^ r ≤ 2 ^ (gap (k + 1) * (4 * hn)) := by
        rw [← Nat.pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_comm (gap (k + 1))]; exact hM_lb)
      have hineq : (PP_den ^ (4 * hn) * 2 ^ (2 * S * (5 * hd - 4 * hn))) ^ r ≤
          (KP * r) ^ (4 * hn) * (PP_num ^ (4 * hn)) ^ r := by
        rw [Nat.mul_pow (PP_den ^ (4 * hn)) (2 ^ (2 * S * (5 * hd - 4 * hn))),
            ← Nat.pow_mul PP_den, ← Nat.pow_mul PP_num]
        calc PP_den ^ (4 * hn * r) * (2 ^ (2 * S * (5 * hd - 4 * hn))) ^ r
            ≤ PP_den ^ (4 * hn * r) * 2 ^ (gap (k + 1) * (4 * hn)) := Nat.mul_le_mul_left _ h2exp
          _ = 2 ^ (gap (k + 1) * (4 * hn)) * PP_den ^ (r * (4 * hn)) := by
              rw [Nat.mul_comm (4 * hn) r, Nat.mul_comm]
          _ ≤ (KP * r) ^ (4 * hn) * PP_num ^ (r * (4 * hn)) := hpowP'
          _ = (KP * r) ^ (4 * hn) * PP_num ^ (4 * hn * r) := by rw [Nat.mul_comm r (4 * hn)]
      exact pow_absorb_21_20
        (PP_den ^ (4 * hn) * 2 ^ (2 * S * (5 * hd - 4 * hn)))
        (PP_num ^ (4 * hn)) KP (4 * hn) T3 r
        (Nat.pow_pos hPP_pos) (by omega) hc3 ht3 (by omega) hineq
    | inr hQ =>
      have hht := syracuse_height_lt k
      have h2nk2 : 2 ^ evIdx (k + 2) * QQ_den ^ r ≤ (24 * KQ * r) * 3 ^ evIdx k * QQ_num ^ r := by
        have hm := Nat.mul_le_mul_left (2 ^ evIdx (k + 1)) hQ
        have hL : 2 ^ evIdx (k + 1) * (2 ^ gap (k + 1) * QQ_den ^ r) = 2 ^ evIdx (k + 2) * QQ_den ^ r := by
          rw [evIdx_succ (k + 1), Nat.pow_add, Nat.mul_assoc]
        have hR : 2 ^ evIdx (k + 1) * (KQ * r * cof k * QQ_num ^ r) ≤
            (24 * KQ * r) * 3 ^ evIdx k * QQ_num ^ r := by
          calc 2 ^ evIdx (k + 1) * (KQ * r * cof k * QQ_num ^ r)
              = KQ * r * (2 ^ evIdx (k + 1) * cof k) * QQ_num ^ r := by ac_rfl
            _ ≤ KQ * r * (24 * 3 ^ evIdx k) * QQ_num ^ r :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_of_lt hht))
            _ = (24 * KQ * r) * 3 ^ evIdx k * QQ_num ^ r := by ac_rfl
        rw [hL] at hm
        exact Nat.le_trans hm hR
      have hpow4 := Nat.pow_le_pow_left h2nk2 4
      have h512 : 512 ^ evIdx k * QQ_den ^ (4 * r) ≤ (24 * KQ * r) ^ 4 * 81 ^ evIdx k * QQ_num ^ (4 * r) := by
        have h9 : 512 ^ evIdx k ≤ (2 ^ evIdx (k + 2)) ^ 4 := by
          rw [show (512 : Nat) = 2 ^ 9 by decide, ← Nat.pow_mul, ← Nat.pow_mul]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        calc 512 ^ evIdx k * QQ_den ^ (4 * r)
            ≤ (2 ^ evIdx (k + 2)) ^ 4 * (QQ_den ^ r) ^ 4 := by
              rw [← Nat.pow_mul QQ_den r 4, Nat.mul_comm r 4]
              exact Nat.mul_le_mul_right _ h9
          _ = (2 ^ evIdx (k + 2) * QQ_den ^ r) ^ 4 := (Nat.mul_pow _ _ 4).symm
          _ ≤ ((24 * KQ * r) * 3 ^ evIdx k * QQ_num ^ r) ^ 4 := hpow4
          _ = (24 * KQ * r) ^ 4 * (3 ^ evIdx k) ^ 4 * (QQ_num ^ r) ^ 4 := by
              rw [Nat.mul_pow ((24 * KQ * r) * 3 ^ evIdx k) (QQ_num ^ r),
                  Nat.mul_pow (24 * KQ * r) (3 ^ evIdx k)]
          _ = (24 * KQ * r) ^ 4 * 81 ^ evIdx k * QQ_num ^ (4 * r) := by
              rw [← Nat.pow_mul 3, Nat.mul_comm (evIdx k) 4, Nat.pow_mul 3 4,
                  show (3 ^ 4 : Nat) = 81 by decide, ← Nat.pow_mul QQ_num r 4, Nat.mul_comm r 4]
      have hpow_hn : 512 ^ (evIdx k * hn) * QQ_den ^ (4 * r * hn) ≤
          (24 * KQ * r) ^ (4 * hn) * 81 ^ (evIdx k * hn) * QQ_num ^ (4 * r * hn) := by
        have hraw := Nat.pow_le_pow_left h512 hn
        have hL : (512 ^ evIdx k * QQ_den ^ (4 * r)) ^ hn =
            512 ^ (evIdx k * hn) * QQ_den ^ (4 * r * hn) := by
          rw [Nat.mul_pow (512 ^ evIdx k) (QQ_den ^ (4 * r)), ← Nat.pow_mul 512, ← Nat.pow_mul QQ_den]
        have hR : ((24 * KQ * r) ^ 4 * 81 ^ evIdx k * QQ_num ^ (4 * r)) ^ hn =
            (24 * KQ * r) ^ (4 * hn) * 81 ^ (evIdx k * hn) * QQ_num ^ (4 * r * hn) := by
          rw [Nat.mul_pow ((24 * KQ * r) ^ 4 * 81 ^ evIdx k) (QQ_num ^ (4 * r)),
              Nat.mul_pow ((24 * KQ * r) ^ 4) (81 ^ evIdx k),
              ← Nat.pow_mul (24 * KQ * r), ← Nat.pow_mul 81, ← Nat.pow_mul QQ_num]
        rw [← hL, ← hR]
        exact hraw
      have hTle : 2 * S * hd * r ≤ evIdx k * hn := by
        have h2Sr : 2 * S * r ≤ gap k := by omega
        calc 2 * S * hd * r = hd * (2 * S * r) := by ac_rfl
          _ ≤ hd * gap k := Nat.mul_le_mul_left hd h2Sr
          _ ≤ hn * evIdx k := hhi
          _ = evIdx k * hn := Nat.mul_comm _ _
      set T := 2 * S * hd * r
      set Δ := evIdx k * hn - T
      have hdecomp : evIdx k * hn = T + Δ := by omega
      rw [hdecomp, Nat.pow_add 512, Nat.pow_add 81] at hpow_hn
      have h81_le : 81 ^ Δ ≤ 512 ^ Δ := Nat.pow_le_pow_left (by decide) Δ
      have hcancel : 512 ^ T * QQ_den ^ (4 * r * hn) ≤
          (24 * KQ * r) ^ (4 * hn) * 81 ^ T * QQ_num ^ (4 * r * hn) := by
        have hstep : (512 ^ T * QQ_den ^ (4 * r * hn)) * 512 ^ Δ ≤
            ((24 * KQ * r) ^ (4 * hn) * 81 ^ T * QQ_num ^ (4 * r * hn)) * 512 ^ Δ := by
          calc (512 ^ T * QQ_den ^ (4 * r * hn)) * 512 ^ Δ
              = 512 ^ T * 512 ^ Δ * QQ_den ^ (4 * r * hn) := by ac_rfl
            _ ≤ (24 * KQ * r) ^ (4 * hn) * (81 ^ T * 81 ^ Δ) * QQ_num ^ (4 * r * hn) := hpow_hn
            _ ≤ (24 * KQ * r) ^ (4 * hn) * (81 ^ T * 512 ^ Δ) * QQ_num ^ (4 * r * hn) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h81_le))
            _ = ((24 * KQ * r) ^ (4 * hn) * 81 ^ T * QQ_num ^ (4 * r * hn)) * 512 ^ Δ := by ac_rfl
        exact Nat.le_of_mul_le_mul_right hstep (Nat.pow_pos (by decide))
      have hineq : (512 ^ (2 * S * hd) * QQ_den ^ (4 * hn)) ^ r ≤
          (24 * KQ * r) ^ (4 * hn) * (81 ^ (2 * S * hd) * QQ_num ^ (4 * hn)) ^ r := by
        rw [Nat.mul_pow (512 ^ (2 * S * hd)) (QQ_den ^ (4 * hn)),
            Nat.mul_pow (81 ^ (2 * S * hd)) (QQ_num ^ (4 * hn)),
            ← Nat.pow_mul 512, ← Nat.pow_mul QQ_den,
            ← Nat.pow_mul 81, ← Nat.pow_mul QQ_num]
        have he1 : 4 * hn * r = 4 * r * hn := by ac_rfl
        rw [he1]
        calc 512 ^ (2 * S * hd * r) * QQ_den ^ (4 * r * hn)
            ≤ (24 * KQ * r) ^ (4 * hn) * 81 ^ (2 * S * hd * r) * QQ_num ^ (4 * r * hn) := hcancel
          _ = (24 * KQ * r) ^ (4 * hn) * (81 ^ (2 * S * hd * r) * QQ_num ^ (4 * r * hn)) := by ac_rfl
      exact pow_absorb_21_20
        (512 ^ (2 * S * hd) * QQ_den ^ (4 * hn))
        (81 ^ (2 * S * hd) * QQ_num ^ (4 * hn))
        (24 * KQ) (4 * hn) T4 r
        (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hQQ_pos))
        (by omega) hc4 ht4 (by omega) hineq
  · have hMeq : M = 3 * (A + B) * r + 3 := Nat.min_eq_right (by omega)
    rw [hMeq] at hsplit
    have h2M_ge : 2 ^ (3 * (A + B) * r) ≤ 2 ^ (3 * (A + B) * r + 3) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    cases hsplit with
    | inl hP =>
      have hineq : (PP_den * 2 ^ (3 * (A + B))) ^ r ≤ (KP * r) ^ 1 * PP_num ^ r := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.pow_one]
        calc PP_den ^ r * 2 ^ (3 * (A + B) * r)
            = 2 ^ (3 * (A + B) * r) * PP_den ^ r := Nat.mul_comm _ _
          _ ≤ 2 ^ (3 * (A + B) * r + 3) * PP_den ^ r := Nat.mul_le_mul_right _ h2M_ge
          _ ≤ KP * r * PP_num ^ r := hP
      exact pow_absorb_21_20
        (PP_den * 2 ^ (3 * (A + B))) PP_num KP 1 T1 r
        hPP_pos (by decide) hc1 ht1 (by omega) hineq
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
      have hQ_trim : 2 ^ (3 * (A + B) * r) * QQ_den ^ r ≤ KQ * r * cof k * QQ_num ^ r :=
        Nat.le_trans (Nat.mul_le_mul_right _ h2M_ge) hQ
      have hQ_ln : 2 ^ (3 * (A + B) * r * ln) * QQ_den ^ (r * ln) ≤
          (KQ * r) ^ ln * (cof k) ^ ln * QQ_num ^ (r * ln) := by
        have hraw := Nat.pow_le_pow_left hQ_trim ln
        have hL : (2 ^ (3 * (A + B) * r) * QQ_den ^ r) ^ ln =
            2 ^ (3 * (A + B) * r * ln) * QQ_den ^ (r * ln) := by
          rw [Nat.mul_pow (2 ^ (3 * (A + B) * r)) (QQ_den ^ r), ← Nat.pow_mul 2, ← Nat.pow_mul QQ_den]
        have hR : (KQ * r * cof k * QQ_num ^ r) ^ ln =
            (KQ * r) ^ ln * (cof k) ^ ln * QQ_num ^ (r * ln) := by
          rw [Nat.mul_pow (KQ * r * cof k) (QQ_num ^ r), Nat.mul_pow (KQ * r) (cof k), ← Nat.pow_mul QQ_num]
        rw [← hL, ← hR]
        exact hraw
      have h2_gap : 2 ^ (2 * S * (ld + ln) * r) ≤ 2 ^ ((ld + ln) * gap k) := by
        apply Nat.pow_le_pow_right (by decide)
        have : 2 * S * r ≤ gap k := by omega
        calc 2 * S * (ld + ln) * r = (ld + ln) * (2 * S * r) := by ac_rfl
          _ ≤ (ld + ln) * gap k := Nat.mul_le_mul_left _ this
      have h3_gap : 3 ^ (ld * gap k) ≤ (3 ^ (4 * S)) ^ ln * 3 ^ (2 * S * ld * r) := by
        have h1 : ld * gap k ≤ 4 * S * ln + 2 * S * ld * r := by
          have : ld * gap k = ld * (2 * S * r) + ld * δ := by rw [hdk_eq, Nat.mul_add]
          have h2 : ld * δ ≤ 2 * ln * (2 * S) := Nat.mul_le_mul hld (by omega)
          have h3 : 2 * ln * (2 * S) = 4 * S * ln := by ac_rfl
          have h4 : ld * (2 * S * r) = 2 * S * ld * r := by ac_rfl
          omega
        rw [← Nat.pow_mul 3, ← Nat.pow_add 3]
        exact Nat.pow_le_pow_right (by decide) h1
      have hcomb := Nat.mul_le_mul hQ_ln hu_bound
      have hcancel :
          2 ^ ((3 * (A + B) * ln + 2 * S * (ld + ln)) * r) * QQ_den ^ (ln * r) ≤
          (24 * KQ * 3 ^ (4 * S) * r) ^ ln * (QQ_num ^ (ln * r) * 3 ^ (2 * S * ld * r)) := by
        have hcof_pos : 0 < (cof k) ^ ln := Nat.pow_pos (by have := (cof_spec k).2; omega)
        have hstep :
            (2 ^ ((3 * (A + B) * ln + 2 * S * (ld + ln)) * r) * QQ_den ^ (ln * r)) * (cof k) ^ ln ≤
            ((24 * KQ * 3 ^ (4 * S) * r) ^ ln * (QQ_num ^ (ln * r) * 3 ^ (2 * S * ld * r))) * (cof k) ^ ln := by
          calc (2 ^ ((3 * (A + B) * ln + 2 * S * (ld + ln)) * r) * QQ_den ^ (ln * r)) * (cof k) ^ ln
              = (2 ^ (3 * (A + B) * r * ln) * QQ_den ^ (r * ln)) * (2 ^ (2 * S * (ld + ln) * r) * (cof k) ^ ln) := by
                rw [Nat.add_mul, Nat.pow_add,
                    show 3 * (A + B) * ln * r = 3 * (A + B) * r * ln by ac_rfl,
                    show ln * r = r * ln by ac_rfl]; ac_rfl
            _ ≤ (2 ^ (3 * (A + B) * r * ln) * QQ_den ^ (r * ln)) * (2 ^ ((ld + ln) * gap k) * (cof k) ^ ln) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2_gap)
            _ ≤ ((KQ * r) ^ ln * (cof k) ^ ln * QQ_num ^ (r * ln)) * (24 ^ ln * 3 ^ (ld * gap k)) := hcomb
            _ ≤ ((KQ * r) ^ ln * (cof k) ^ ln * QQ_num ^ (r * ln)) *
                (24 ^ ln * ((3 ^ (4 * S)) ^ ln * 3 ^ (2 * S * ld * r))) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3_gap)
            _ = ((24 * KQ * 3 ^ (4 * S) * r) ^ ln * (QQ_num ^ (ln * r) * 3 ^ (2 * S * ld * r))) * (cof k) ^ ln := by
                have hK : (24 * KQ * 3 ^ (4 * S) * r) ^ ln = 24 ^ ln * (KQ * r) ^ ln * (3 ^ (4 * S)) ^ ln := by
                  rw [show 24 * KQ * 3 ^ (4 * S) * r = 24 * (KQ * r) * 3 ^ (4 * S) by ac_rfl,
                      Nat.mul_pow, Nat.mul_pow]
                rw [hK, show r * ln = ln * r by ac_rfl]; ac_rfl
        exact Nat.le_of_mul_le_mul_right hstep hcof_pos
      have hineq : (QQ_den ^ ln * 2 ^ (3 * (A + B) * ln + 2 * S * (ld + ln))) ^ r ≤
          (24 * KQ * 3 ^ (4 * S) * r) ^ ln * (QQ_num ^ ln * 3 ^ (2 * S * ld)) ^ r := by
        rw [Nat.mul_pow (QQ_den ^ ln) (2 ^ (3 * (A + B) * ln + 2 * S * (ld + ln))),
            Nat.mul_pow (QQ_num ^ ln) (3 ^ (2 * S * ld)),
            ← Nat.pow_mul QQ_den, ← Nat.pow_mul 2,
            ← Nat.pow_mul QQ_num, ← Nat.pow_mul 3]
        calc QQ_den ^ (ln * r) * 2 ^ ((3 * (A + B) * ln + 2 * S * (ld + ln)) * r)
            = 2 ^ ((3 * (A + B) * ln + 2 * S * (ld + ln)) * r) * QQ_den ^ (ln * r) := Nat.mul_comm _ _
          _ ≤ (24 * KQ * 3 ^ (4 * S) * r) ^ ln * (QQ_num ^ (ln * r) * 3 ^ (2 * S * ld * r)) := hcancel
      exact pow_absorb_21_20
        (QQ_den ^ ln * 2 ^ (3 * (A + B) * ln + 2 * S * (ld + ln)))
        (QQ_num ^ ln * 3 ^ (2 * S * ld))
        (24 * KQ * 3 ^ (4 * S)) ln T2 r
        (Nat.mul_pos (Nat.pow_pos hQQ_pos) (Nat.pow_pos (by decide)))
        hln hc2 ht2 (by omega) hineq

private theorem pade_step_iv1 (k : Nat)
    (hlo : 1 * evIdx k ≤ 2 * gap k)
    (hhi : 45 * gap k ≤ 23 * evIdx k)
    (hbig : 30000000 ≤ evIdx k) :
    4 * evIdx (k + 2) ≤ 9 * evIdx k := by
  have hdk : 15000000 ≤ gap k := by omega
  have hr_big : 200000 ≤ gap k / (2 * 25) := by omega
  exact pade_interval_step 1 2 23 45 14 10 25 8 9 24 24 264 31 111 k
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hlo hhi hr_big
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)

private theorem pade_step_iv2 (k : Nat)
    (hlo : 23 * evIdx k ≤ 45 * gap k)
    (hhi : 23 * gap k ≤ 12 * evIdx k)
    (hbig : 30000000 ≤ evIdx k) :
    4 * evIdx (k + 2) ≤ 9 * evIdx k := by
  have hdk : 15000000 ≤ gap k := by omega
  have hr_big : 200000 ≤ gap k / (2 * 15) := by omega
  exact pade_interval_step 23 45 12 23 8 6 15 6 7 24 23 172 29 77 k
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hlo hhi hr_big
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)

private theorem pade_step_iv3 (k : Nat)
    (hlo : 12 * evIdx k ≤ 23 * gap k)
    (hhi : 32 * gap k ≤ 17 * evIdx k)
    (hbig : 30000000 ≤ evIdx k) :
    4 * evIdx (k + 2) ≤ 9 * evIdx k := by
  have hdk : 15000000 ≤ gap k := by omega
  have hr_big : 200000 ≤ gap k / (2 * 33) := by omega
  exact pade_interval_step 12 23 17 32 17 13 33 9 11 24 25 345 32 137 k
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hlo hhi hr_big
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)

private theorem pade_step_iv4 (k : Nat)
    (hlo : 17 * evIdx k ≤ 32 * gap k)
    (hhi : 35 * gap k ≤ 19 * evIdx k)
    (hbig : 30000000 ≤ evIdx k) :
    4 * evIdx (k + 2) ≤ 9 * evIdx k := by
  have hdk : 15000000 ≤ gap k := by omega
  have hr_big : 200000 ≤ gap k / (2 * 37) := by omega
  exact pade_interval_step 17 32 19 35 18 14 37 3 4 24 22 383 29 150 k
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hlo hhi hr_big
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)

private theorem pade_step_iv5 (k : Nat)
    (hlo : 19 * evIdx k ≤ 35 * gap k)
    (hhi : 29 * gap k ≤ 16 * evIdx k)
    (hbig : 30000000 ≤ evIdx k) :
    4 * evIdx (k + 2) ≤ 9 * evIdx k := by
  have hdk : 15000000 ≤ gap k := by omega
  have hr_big : 200000 ≤ gap k / (2 * 32) := by omega
  exact pade_interval_step 19 35 16 29 15 12 32 5 7 24 23 336 30 133 k
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hlo hhi hr_big
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)

private theorem pade_step_iv6 (k : Nat)
    (hlo : 16 * evIdx k ≤ 29 * gap k)
    (hhi : 34 * gap k ≤ 19 * evIdx k)
    (hbig : 30000000 ≤ evIdx k) :
    4 * evIdx (k + 2) ≤ 9 * evIdx k := by
  have hdk : 15000000 ≤ gap k := by omega
  have hr_big : 200000 ≤ gap k / (2 * 35) := by omega
  exact pade_interval_step 16 29 19 34 16 13 35 7 10 24 25 364 31 143 k
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hlo hhi hr_big
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)

private theorem pade_step_iv7 (k : Nat)
    (hlo : 19 * evIdx k ≤ 34 * gap k)
    (hhi : 7 * gap k ≤ 4 * evIdx k)
    (hbig : 30000000 ≤ evIdx k) :
    4 * evIdx (k + 2) ≤ 9 * evIdx k := by
  have hdk : 15000000 ≤ gap k := by omega
  have hr_big : 200000 ≤ gap k / (2 * 14) := by omega
  exact pade_interval_step 19 34 4 7 6 5 14 7 11 25 24 162 28 72 k
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hlo hhi hr_big
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)

private theorem pade_step_iv8 (k : Nat)
    (hlo : 4 * evIdx k ≤ 7 * gap k)
    (hhi : 29 * gap k ≤ 17 * evIdx k)
    (hbig : 30000000 ≤ evIdx k) :
    4 * evIdx (k + 2) ≤ 9 * evIdx k := by
  have hdk : 15000000 ≤ gap k := by omega
  have hr_big : 200000 ≤ gap k / (2 * 37) := by omega
  exact pade_interval_step 4 7 17 29 15 13 37 3 5 25 22 381 29 149 k
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hlo hhi hr_big
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)

private theorem consecutive_gap_step_3_2 (k : Nat) (hk : 30000000 ≤ evIdx k) :
    2 * evIdx (k + 1) ≤ 3 * evIdx k ∨ 4 * evIdx (k + 2) ≤ 9 * evIdx k := by
  by_cases h1 : 2 * evIdx (k + 1) ≤ 3 * evIdx k
  · exact Or.inl h1
  · right
    have hlo0 : 1 * evIdx k ≤ 2 * gap k := by rw [evIdx_succ] at h1; omega
    have helem := evIdx_elementary_step k
    have hhi_top : 29 * gap k ≤ 17 * evIdx k := by rw [evIdx_succ] at helem; omega
    by_cases c1 : 45 * gap k ≤ 23 * evIdx k
    · exact pade_step_iv1 k hlo0 c1 hk
    · by_cases c2 : 23 * gap k ≤ 12 * evIdx k
      · exact pade_step_iv2 k (by omega) c2 hk
      · by_cases c3 : 32 * gap k ≤ 17 * evIdx k
        · exact pade_step_iv3 k (by omega) c3 hk
        · by_cases c4 : 35 * gap k ≤ 19 * evIdx k
          · exact pade_step_iv4 k (by omega) c4 hk
          · by_cases c5 : 29 * gap k ≤ 16 * evIdx k
            · exact pade_step_iv5 k (by omega) c5 hk
            · by_cases c6 : 34 * gap k ≤ 19 * evIdx k
              · exact pade_step_iv6 k (by omega) c6 hk
              · by_cases c7 : 7 * gap k ≤ 4 * evIdx k
                · exact pade_step_iv7 k (by omega) c7 hk
                · exact pade_step_iv8 k (by omega) hhi_top hk

private theorem evIdx_beats_three_halves_ind (k : Nat) :
    2 ^ k * evIdx k ≤ 49000000 * 3 ^ k ∨
    (2 ^ (k + 1) * evIdx (k + 1) ≤ 49000000 * 3 ^ (k + 1) ∧
     2 ^ k * evIdx k ≤ 98000000 * 3 ^ k) := by
  induction k with
  | zero =>
    left
    simp [evIdx]
  | succ k ih =>
    cases ih with
    | inr hright =>
      exact Or.inl hright.1
    | inl hk =>
      by_cases hsmall : evIdx k < 30000000
      · left
        have he := evIdx_elementary_step k
        have hle : evIdx (k + 1) ≤ 49000000 := by omega
        have h23 : 2 ^ (k + 1) ≤ 3 ^ (k + 1) := Nat.pow_le_pow_left (by decide) (k + 1)
        calc 2 ^ (k + 1) * evIdx (k + 1)
            ≤ 3 ^ (k + 1) * 49000000 := Nat.mul_le_mul h23 hle
          _ = 49000000 * 3 ^ (k + 1) := Nat.mul_comm _ _
      · have hbig : 30000000 ≤ evIdx k := by omega
        cases consecutive_gap_step_3_2 k hbig with
        | inl h1 =>
          left
          calc 2 ^ (k + 1) * evIdx (k + 1)
              = 2 ^ k * (2 * evIdx (k + 1)) := by rw [Nat.pow_succ]; ac_rfl
            _ ≤ 2 ^ k * (3 * evIdx k) := Nat.mul_le_mul_left _ h1
            _ = 3 * (2 ^ k * evIdx k) := by ac_rfl
            _ ≤ 3 * (49000000 * 3 ^ k) := Nat.mul_le_mul_left 3 hk
            _ = 49000000 * 3 ^ (k + 1) := by rw [Nat.pow_succ]; ac_rfl
        | inr h2 =>
          right
          refine ⟨?_, ?_⟩
          · calc 2 ^ (k + 2) * evIdx (k + 2)
                = 2 ^ k * (4 * evIdx (k + 2)) := by rw [Nat.pow_succ, Nat.pow_succ]; ring
              _ ≤ 2 ^ k * (9 * evIdx k) := Nat.mul_le_mul_left _ h2
              _ = 9 * (2 ^ k * evIdx k) := by ac_rfl
              _ ≤ 9 * (49000000 * 3 ^ k) := Nat.mul_le_mul_left 9 hk
              _ = 49000000 * 3 ^ (k + 2) := by rw [Nat.pow_succ, Nat.pow_succ]; ring
          · have he := evIdx_elementary_step k
            have hlt3 : evIdx (k + 1) ≤ 3 * evIdx k := by omega
            calc 2 ^ (k + 1) * evIdx (k + 1)
                ≤ 2 ^ (k + 1) * (3 * evIdx k) := Nat.mul_le_mul_left _ hlt3
              _ = 2 * 3 * (2 ^ k * evIdx k) := by rw [Nat.pow_succ]; ac_rfl
              _ ≤ 2 * 3 * (49000000 * 3 ^ k) := Nat.mul_le_mul_left _ hk
              _ = 98000000 * 3 ^ (k + 1) := by rw [Nat.pow_succ]; ring

private theorem evIdx_beats_three_halves (k : Nat) :
    2 ^ k * evIdx k ≤ 98000000 * 3 ^ k := by
  cases evIdx_beats_three_halves_ind k with
  | inl h =>
    have : 49000000 * 3 ^ k ≤ 98000000 * 3 ^ k := Nat.mul_le_mul_right _ (by decide)
    exact Nat.le_trans h this
  | inr h => exact h.2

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

/-- **Public Theorem 1 (Breaking the Antihydra `3 / 2` Barrier)**:
For the Antihydra orbit (`a 0 = 8`, `a (n + 1) = (3 * a n) / 2`), the even-index count `E(n)`
satisfies `2 ^ E(n) * (n + 1) ≤ 100000000 * 3 ^ E(n)` for every `n`, giving
`E(n) ≥ log_{3/2}(n) - O(1) ≈ 2.46630 * ln(n)` (+13.6% past `log_2(3)` and +11.5% past `R3`). -/
theorem antihydra_beats_three_halves_barrier
    (a : ℕ → ℕ) (a0 : a 0 = 8) (ha : ∀ n, a (n + 1) = (3 * a n) / 2) :
    ∀ n : ℕ,
      2 ^ ((List.range n).map (fun i => if a i % 2 = 0 then 1 else 0)).sum * (n + 1) ≤
        100000000 * 3 ^ ((List.range n).map (fun i => if a i % 2 = 0 then 1 else 0)).sum := by
  have haeq : a = aSeq := funext (aSeq_unique a a0 ha)
  subst haeq
  intro n
  rw [← evCountSeq_eq_list_sum n]
  set k := evCountSeq n
  have hle : n ≤ evIdx k := le_evIdx_evCountSeq n
  have hb := evIdx_beats_three_halves k
  have h23 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
  calc 2 ^ k * (n + 1)
      = 2 ^ k * n + 2 ^ k := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ 2 ^ k * evIdx k + 3 ^ k := Nat.add_le_add (Nat.mul_le_mul_left _ hle) h23
    _ ≤ 98000000 * 3 ^ k + 3 ^ k := Nat.add_le_add_right hb _
    _ ≤ 100000000 * 3 ^ k := by omega

/- ### Section 7: Universal Kummer-Carry Divisor Theorem for Pade Approximants of `(1 - z)^s` -/

private def vpAux (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, m => if p ≤ 1 then 0 else if m % p = 0 then 1 + vpAux p fuel (m / p) else 0

private def vp (p m : Nat) : Nat := vpAux p m m

private theorem vpAux_spec (p : Nat) (hp : 1 < p) :
    ∀ fuel m, 0 < m → m ≤ fuel →
      p ^ vpAux p fuel m ∣ m ∧ ¬ (p ^ (vpAux p fuel m + 1) ∣ m) := by
  intro fuel
  induction fuel with
  | zero => intro m hm hle; omega
  | succ fuel ih =>
    intro m hm hle
    unfold vpAux
    rw [if_neg (by omega : ¬ p ≤ 1)]
    by_cases hd : m % p = 0
    · rw [if_pos hd]
      have hdiv_pos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mod_eq_zero hd)) (by omega)
      have hdiv_lt : m / p < m := Nat.div_lt_self hm hp
      have hm_eq : p * (m / p) = m := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)
      obtain ⟨h1, h2⟩ := ih (m / p) hdiv_pos (by omega)
      constructor
      · have h1' := Nat.mul_dvd_mul_left p h1
        rw [hm_eq] at h1'
        rwa [Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm _ p]
      · intro hbad
        rw [show 1 + vpAux p fuel (m / p) + 1 = (vpAux p fuel (m / p) + 1) + 1 by omega,
            Nat.pow_succ, Nat.mul_comm _ p] at hbad
        conv_rhs at hbad => rw [← hm_eq]
        exact h2 ((Nat.mul_dvd_mul_iff_left (by omega : 0 < p)).mp hbad)
    · rw [if_neg hd]
      constructor
      · simp
      · simp only [Nat.zero_add, Nat.pow_one]
        intro hbad
        exact hd (Nat.mod_eq_zero_of_dvd hbad)

private theorem vpAux_eq (p : Nat) (hp : 1 < p) :
    ∀ fuel1 fuel2 m, 0 < m → m ≤ fuel1 → m ≤ fuel2 → vpAux p fuel1 m = vpAux p fuel2 m := by
  intro fuel1 fuel2 m hm h1 h2
  have ⟨a1, a2⟩ := vpAux_spec p hp fuel1 m hm h1
  have ⟨b1, b2⟩ := vpAux_spec p hp fuel2 m hm h2
  by_contra hne
  have hpow : ∀ u v : Nat, u < v → p ^ (u + 1) ∣ p ^ v := by
    intro u v huv
    refine ⟨p ^ (v - (u + 1)), ?_⟩
    rw [← Nat.pow_add, show u + 1 + (v - (u + 1)) = v by omega]
  by_cases hlt : vpAux p fuel1 m < vpAux p fuel2 m
  · exact a2 (Nat.dvd_trans (hpow _ _ hlt) b1)
  · exact b2 (Nat.dvd_trans (hpow _ _ (by omega)) a1)

private theorem vp_mul_prime_base (p m : Nat) (hp : 1 < p) (hm : 0 < m) :
    vp p (p * m) = 1 + vp p m := by
  unfold vp
  have hpm_pos : 0 < p * m := Nat.mul_pos (by omega) hm
  have hpm_eq : vpAux p (p * m) (p * m) = vpAux p (p * m - 1 + 1) (p * m) := by
    rw [Nat.sub_add_cancel (by omega)]
  rw [hpm_eq]
  conv_lhs => unfold vpAux
  rw [if_neg (by omega : ¬ p ≤ 1), if_pos (Nat.mul_mod_right p m),
      Nat.mul_div_cancel_left m (by omega : 0 < p)]
  congr 1
  have hle : m ≤ p * m - 1 := by
    have : 2 * m ≤ p * m := Nat.mul_le_mul_right m hp
    omega
  exact vpAux_eq p hp (p * m - 1) m m hm hle (Nat.le_refl m)

private theorem vp_eq_zero_of_not_dvd (p m : Nat) (hp : 1 < p) (hm : 0 < m) (hnd : m % p ≠ 0) :
    vp p m = 0 := by
  unfold vp
  have hm_eq : vpAux p m m = vpAux p (m - 1 + 1) m := by rw [Nat.sub_add_cancel (by omega)]
  rw [hm_eq]
  unfold vpAux
  rw [if_neg (by omega : ¬ p ≤ 1), if_neg hnd]

private def factValAux (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if p ≤ 1 then 0 else n / p + factValAux p fuel (n / p)

private def factVal (p n : Nat) : Nat := factValAux p n n

private theorem factValAux_zero (p : Nat) (hp : 1 < p) :
    ∀ fuel : Nat, factValAux p fuel 0 = 0 := by
  intro fuel
  induction fuel with
  | zero => rfl
  | succ f ih =>
    conv_lhs => unfold factValAux
    rw [if_neg (by omega : ¬ p ≤ 1), Nat.zero_div, Nat.zero_add, ih]

private theorem factValAux_eq (p : Nat) (hp : 1 < p) :
    ∀ fuel1 fuel2 n, n ≤ fuel1 → n ≤ fuel2 → factValAux p fuel1 n = factValAux p fuel2 n := by
  intro fuel1
  induction fuel1 with
  | zero =>
    intro fuel2 n h1 h2
    have hn0 : n = 0 := by omega
    subst hn0
    rw [factValAux_zero p hp fuel2]
    rfl
  | succ f1 ih =>
    intro fuel2 n h1 h2
    cases fuel2 with
    | zero =>
      have hn0 : n = 0 := by omega
      subst hn0
      rw [factValAux_zero p hp (f1 + 1)]
      rfl
    | succ f2 =>
      conv_lhs => unfold factValAux
      conv_rhs => unfold factValAux
      rw [if_neg (by omega : ¬ p ≤ 1), if_neg (by omega : ¬ p ≤ 1)]
      congr 1
      by_cases hn0 : n = 0
      · subst hn0
        rw [Nat.zero_div, factValAux_zero p hp f1, factValAux_zero p hp f2]
      · have hlt : n / p < n := Nat.div_lt_self (by omega) hp
        exact ih f2 (n / p) (by omega) (by omega)

private theorem factVal_unfold (p n : Nat) (hp : 1 < p) :
    factVal p n = n / p + factVal p (n / p) := by
  by_cases hn0 : n = 0
  · subst hn0; simp [factVal, factValAux]
  · unfold factVal
    have h1 : factValAux p n n = factValAux p (n - 1 + 1) n := by rw [Nat.sub_add_cancel (by omega)]
    rw [h1]
    conv_lhs => unfold factValAux
    rw [if_neg (by omega : ¬ p ≤ 1)]
    congr 1
    have hlt : n / p < n := Nat.div_lt_self (by omega) hp
    exact factValAux_eq p hp (n - 1) (n / p) (n / p) (by omega) (Nat.le_refl _)

private theorem factVal_succ (p : Nat) (hp : 1 < p) :
    ∀ n : Nat, factVal p (n + 1) = factVal p n + vp p (n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [factVal_unfold p (n + 1) hp, factVal_unfold p n hp]
    by_cases hd : (n + 1) % p = 0
    · set m := (n + 1) / p
      have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hd)) (by omega)
      have hpm : p * m = n + 1 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)
      have hndiv : n / p = m - 1 := by
        have : n = p * (m - 1) + (p - 1) := by
          have : p * (m - 1) + p = p * m := by
            rw [← Nat.mul_add_one, Nat.sub_add_cancel hm_pos]
          omega
        rw [this, Nat.mul_add_div (by omega : 0 < p), Nat.div_eq_of_lt (by omega : p - 1 < p), Nat.add_zero]
      have hlt_n : m - 1 < n := by
        have : 2 * m ≤ p * m := Nat.mul_le_mul_right m hp
        omega
      have ih_m := ih (m - 1) hlt_n
      rw [Nat.sub_add_cancel hm_pos] at ih_m
      have hvp := vp_mul_prime_base p m hp hm_pos
      rw [hpm] at hvp
      rw [hndiv, ih_m, hvp]
      omega
    · have hndiv : (n + 1) / p = n / p := by
        have h1 := Nat.div_add_mod n p
        have h2 := Nat.mod_lt n (by omega : 0 < p)
        by_cases htop : n % p + 1 = p
        · exfalso
          have : n + 1 = p * (n / p + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
          rw [this, Nat.mul_mod_right] at hd; exact hd rfl
        · have hlt_rem : n % p + 1 < p := by omega
          have heq : n + 1 = p * (n / p) + (n % p + 1) := by omega
          rw [heq, Nat.mul_add_div (by omega : 0 < p), Nat.div_eq_of_lt hlt_rem, Nat.add_zero]
      have hvp := vp_eq_zero_of_not_dvd p (n + 1) hp (by omega) hd
      rw [hndiv, hvp, Nat.add_zero]

private theorem prime_pow_mul_exact (p : Nat) (hp : Nat.Prime p) (a b va vb : Nat)
    (ha1 : p ^ va ∣ a) (ha2 : ¬ (p ^ (va + 1) ∣ a))
    (hb1 : p ^ vb ∣ b) (hb2 : ¬ (p ^ (vb + 1) ∣ b)) :
    p ^ (va + vb) ∣ a * b ∧ ¬ (p ^ (va + vb + 1) ∣ a * b) := by
  constructor
  · rw [Nat.pow_add]
    exact Nat.mul_dvd_mul ha1 hb1
  · intro hbad
    obtain ⟨qa, hqa⟩ := ha1
    obtain ⟨qb, hqb⟩ := hb1
    have hnda : ¬ (p ∣ qa) := by
      intro h
      obtain ⟨r, hr⟩ := h
      apply ha2
      refine ⟨r, ?_⟩
      rw [hqa, hr, Nat.pow_succ]; ac_rfl
    have hndb : ¬ (p ∣ qb) := by
      intro h
      obtain ⟨r, hr⟩ := h
      apply hb2
      refine ⟨r, ?_⟩
      rw [hqb, hr, Nat.pow_succ]; ac_rfl
    have hmul_eq : a * b = p ^ (va + vb) * (qa * qb) := by
      rw [hqa, hqb, Nat.pow_add]; ac_rfl
    rw [hmul_eq, Nat.pow_succ] at hbad
    have hdvd : p ∣ qa * qb := (Nat.mul_dvd_mul_iff_left (Nat.pow_pos hp.pos)).mp hbad
    cases hp.dvd_mul.mp hdvd with
    | inl h => exact hnda h
    | inr h => exact hndb h

private theorem factVal_factorial_exact (p : Nat) (hp : Nat.Prime p) :
    ∀ n : Nat, p ^ factVal p n ∣ n.factorial ∧ ¬ (p ^ (factVal p n + 1) ∣ n.factorial) := by
  intro n
  induction n with
  | zero =>
    have h0 : factVal p 0 = 0 := by simp [factVal, factValAux]
    rw [h0, Nat.pow_zero, Nat.zero_add, Nat.pow_one, Nat.factorial_zero]
    exact ⟨Nat.one_dvd 1, fun h => by have := Nat.le_of_dvd (by decide) h; have := hp.two_le; omega⟩
  | succ n ih =>
    rw [factVal_succ p hp.one_lt n, Nat.factorial_succ, Nat.mul_comm]
    have hvp := vpAux_spec p hp.one_lt (n + 1) (n + 1) (by omega) (Nat.le_refl _)
    exact prime_pow_mul_exact p hp n.factorial (n + 1) (factVal p n) (vp p (n + 1)) ih.1 ih.2 hvp.1 hvp.2

private theorem factVal_mono (p : Nat) (hp : 1 < p) :
    ∀ {a b : Nat}, a ≤ b → factVal p a ≤ factVal p b := by
  intro a b hab
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    exact Nat.le_refl _
  | succ b ih =>
    by_cases h : a ≤ b
    · rw [factVal_succ p hp b]
      have := ih h
      omega
    · have ha1 : a = b + 1 := by omega
      subst ha1
      exact Nat.le_refl _

private theorem factVal_add_ge (p : Nat) (hp : 1 < p) :
    ∀ n a b : Nat, a + b ≤ n → factVal p a + factVal p b ≤ factVal p (a + b) := by
  intro n
  induction n with
  | zero =>
    intro a b h
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; simp [factVal, factValAux]
  | succ n ih =>
    intro a b h
    rw [factVal_unfold p a hp, factVal_unfold p b hp, factVal_unfold p (a + b) hp]
    have hdiv : a / p + b / p ≤ (a + b) / p := by
      have ha := Nat.div_add_mod a p
      have hb := Nat.div_add_mod b p
      have hab := Nat.div_add_mod (a + b) p
      have hm := Nat.mod_lt (a + b) (by omega : 0 < p)
      have hmul : p * (a / p + b / p) ≤ p * ((a + b) / p) + (a + b) % p := by
        rw [Nat.mul_add]; omega
      by_contra hlt
      have hgt : (a + b) / p + 1 ≤ a / p + b / p := by omega
      have : p * ((a + b) / p + 1) ≤ p * (a / p + b / p) := Nat.mul_le_mul_left p hgt
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    have hsum_le : a / p + b / p ≤ n := by
      by_cases hab0 : a + b = 0
      · have ha0 : a = 0 := by omega
        have hb0 : b = 0 := by omega
        subst ha0
        subst hb0
        simp
      · have hlt : (a + b) / p < a + b := Nat.div_lt_self (by omega) hp
        omega
    have hrec := ih (a / p) (b / p) hsum_le
    have hmono := factVal_mono p hp hdiv
    omega

private theorem factVal_add_carry (p : Nat) (hp : 1 < p) :
    ∀ m a b : Nat, 1 ≤ m → p ^ m ≤ a % p ^ m + b % p ^ m →
      factVal p a + factVal p b + 1 ≤ factVal p (a + b) := by
  intro m
  induction m with
  | zero => intro a b hm; omega
  | succ m ih =>
    intro a b _ hcarry
    rw [factVal_unfold p a hp, factVal_unfold p b hp, factVal_unfold p (a + b) hp]
    by_cases h1 : p ≤ a % p + b % p
    · have hdiv : a / p + b / p + 1 ≤ (a + b) / p := by
        have ha := Nat.div_add_mod a p
        have hb := Nat.div_add_mod b p
        have hab := Nat.div_add_mod (a + b) p
        have hm1 := Nat.mod_lt (a + b) (by omega : 0 < p)
        by_contra hlt
        have hle : (a + b) / p ≤ a / p + b / p := by omega
        have : p * ((a + b) / p) ≤ p * (a / p + b / p) := Nat.mul_le_mul_left p hle
        rw [Nat.mul_add] at this
        omega
      have hrec := factVal_add_ge p hp (a / p + b / p) (a / p) (b / p) (Nat.le_refl _)
      have hmono := factVal_mono p hp (by omega : a / p + b / p ≤ (a + b) / p)
      omega
    · cases m with
      | zero =>
        rw [Nat.pow_one] at hcarry
        omega
      | succ m =>
        have hmod_split : ∀ x : Nat, x % p ^ (m + 2) = p * ((x / p) % p ^ (m + 1)) + x % p := by
          intro x
          have hpow : p ^ (m + 2) = p * p ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          have hx1 := Nat.div_add_mod x p
          have hx2 := Nat.div_add_mod (x / p) (p ^ (m + 1))
          have hlt1 : x % p < p := Nat.mod_lt x (by omega)
          have hlt2 : (x / p) % p ^ (m + 1) < p ^ (m + 1) := Nat.mod_lt _ (Nat.pow_pos (by omega))
          have hlt_comb : p * ((x / p) % p ^ (m + 1)) + x % p < p * p ^ (m + 1) := by
            have hle : (x / p) % p ^ (m + 1) + 1 ≤ p ^ (m + 1) := by omega
            have hmul := Nat.mul_le_mul_left p hle
            rw [Nat.mul_add, Nat.mul_one] at hmul
            omega
          have hdecomp : x = (p * p ^ (m + 1)) * ((x / p) / p ^ (m + 1)) +
              (p * ((x / p) % p ^ (m + 1)) + x % p) := by
            calc x = p * (x / p) + x % p := hx1.symm
              _ = p * (p ^ (m + 1) * ((x / p) / p ^ (m + 1)) + (x / p) % p ^ (m + 1)) + x % p := by
                  rw [hx2]
              _ = (p * p ^ (m + 1)) * ((x / p) / p ^ (m + 1)) +
                  (p * ((x / p) % p ^ (m + 1)) + x % p) := by ring
          rw [hpow]
          conv_lhs => rw [hdecomp]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_comb]
        have ha_s := hmod_split a
        have hb_s := hmod_split b
        have hpow : p ^ (m + 2) = p * p ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [ha_s, hb_s, hpow] at hcarry
        have hcarry_sub : p ^ (m + 1) ≤ (a / p) % p ^ (m + 1) + (b / p) % p ^ (m + 1) := by
          by_contra hlt
          have hle : (a / p) % p ^ (m + 1) + (b / p) % p ^ (m + 1) + 1 ≤ p ^ (m + 1) := by omega
          have := Nat.mul_le_mul_left p hle
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at this
          omega
        have hdiv : a / p + b / p ≤ (a + b) / p := by
          have ha := Nat.div_add_mod a p
          have hb := Nat.div_add_mod b p
          have hab := Nat.div_add_mod (a + b) p
          have hm1 := Nat.mod_lt (a + b) (by omega : 0 < p)
          by_contra hlt
          have hgt : (a + b) / p + 1 ≤ a / p + b / p := by omega
          have := Nat.mul_le_mul_left p hgt
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at this
          omega
        have hrec := ih (a / p) (b / p) (by omega) hcarry_sub
        have hmono := factVal_mono p hp hdiv
        omega

private theorem prime_pow_carry_dvd_choose (p m a b : Nat)
    (hp : Nat.Prime p) (hm : 1 ≤ m) (hcarry : p ^ m ≤ a % p ^ m + b % p ^ m) :
    p ∣ Nat.choose (a + b) a := by
  have hfac := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at hfac
  have hcarry_v := factVal_add_carry p hp.one_lt m a b hm hcarry
  have ha := factVal_factorial_exact p hp a
  have hb := factVal_factorial_exact p hp b
  have hab := factVal_factorial_exact p hp (a + b)
  have hprod := prime_pow_mul_exact p hp a.factorial b.factorial (factVal p a) (factVal p b) ha.1 ha.2 hb.1 hb.2
  have hpow_dvd : p ^ (factVal p a + factVal p b + 1) ∣ (a + b).factorial := by
    refine Nat.dvd_trans ?_ hab.1
    refine ⟨p ^ (factVal p (a + b) - (factVal p a + factVal p b + 1)), ?_⟩
    rw [← Nat.pow_add, Nat.add_sub_of_le hcarry_v]
  rw [← hfac, Nat.mul_assoc] at hpow_dvd
  by_contra hnd
  have hc0 : p ^ 0 ∣ Nat.choose (a + b) a ∧ ¬ (p ^ (0 + 1) ∣ Nat.choose (a + b) a) := by
    simp [hnd]
  have hfull := prime_pow_mul_exact p hp (Nat.choose (a + b) a) (a.factorial * b.factorial)
    0 (factVal p a + factVal p b) hc0.1 hc0.2 hprod.1 hprod.2
  rw [Nat.zero_add] at hfull
  exact hfull.2 hpow_dvd

private theorem sub_mod_cases (x y M : Nat) (hM : 0 < M) (hyx : y ≤ x) :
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
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      omega
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-- **Public Theorem 2 (Universal Kummer-Carry Divisor Theorem for Pade Approximants of `(1 - z)^s`)**:
For every `q < s`, `p`, prime `l`, and prime power `M = l^m` (`m ≥ 1`), if
`(s - q - 1) % M + p % M + q % M ≥ 2 * M - 1`, then `l` divides every polynomial coefficient of
both Pade polynomials `P_{s,p,q}(z)` and `Q_{s,p,q}(z)`. -/
theorem pade_universal_kummer_carry_divisor
    (s p q l m : ℕ) (hq : q < s) (hl : Nat.Prime l) (hm : 1 ≤ m)
    (hcarry : (s - q - 1) % (l ^ m) + p % (l ^ m) + q % (l ^ m) ≥ 2 * (l ^ m) - 1) :
    (∀ j ≤ p, l ∣ Nat.choose (s - q - 1 + j) j * Nat.choose (p + q - j) q) ∧
    (∀ k ≤ q, l ∣ Nat.choose (s + p) k * Nat.choose (p + q - k) p) := by
  set M := l ^ m
  have hMpos : 0 < M := Nat.pow_pos hl.pos
  have hM2 : 2 ≤ M := by
    calc 2 ≤ l := hl.two_le
      _ = l ^ 1 := (Nat.pow_one l).symm
      _ ≤ l ^ m := Nat.pow_le_pow_right hl.pos hm
  set u := (s - q - 1) % M
  set v := p % M
  set w := q % M
  have hu : u < M := Nat.mod_lt _ hMpos
  have hv : v < M := Nat.mod_lt _ hMpos
  have hw : w < M := Nat.mod_lt _ hMpos
  constructor
  · intro j hj
    set J := j % M
    have hJ : J < M := Nat.mod_lt _ hMpos
    have hsub := sub_mod_cases p j M hMpos hj
    by_cases hc1 : M ≤ u + J
    · apply dvd_mul_of_dvd_left
      have hsymm : Nat.choose (s - q - 1 + j) j = Nat.choose ((s - q - 1) + j) (s - q - 1) := by
        rw [Nat.choose_symm_add]
      rw [hsymm]
      exact prime_pow_carry_dvd_choose l m (s - q - 1) j hl hm hc1
    · apply dvd_mul_of_dvd_right
      have hadd : p + q - j = (p - j) + q := by omega
      rw [hadd, ← Nat.choose_symm_add]
      have hc2 : M ≤ (p - j) % M + w := by
        by_cases hJv : J ≤ v
        · rw [hsub.1 hJv]; omega
        · rw [hsub.2 (by omega)]; omega
      exact prime_pow_carry_dvd_choose l m (p - j) q hl hm hc2
  · intro k hk
    set K := k % M
    have hK : K < M := Nat.mod_lt _ hMpos
    have hsp_eq : s + p = (s - q - 1) + p + q + 1 := by omega
    have hT_eq : (s + p) % M = u + v + w + 1 - 2 * M := by
      have h1 : ((s - q - 1) + p + q + 1) % M = (u + v + w + 1) % M := by
        dsimp [u, v, w]
        simp only [Nat.add_mod, Nat.mod_mod]
      rw [hsp_eq, h1]
      have h2 : u + v + w + 1 = M * 2 + (u + v + w + 1 - 2 * M) := by omega
      conv_lhs => rw [h2]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    set T := (s + p) % M
    have hsub_sp := sub_mod_cases (s + p) k M hMpos (by omega)
    have hsub_q := sub_mod_cases q k M hMpos hk
    by_cases hTK : T < K
    · apply dvd_mul_of_dvd_left
      have h1 : s + p = (s + p - k) + k := by omega
      rw [h1, ← Nat.choose_symm_add]
      have hc1 : M ≤ (s + p - k) % M + K := by
        rw [hsub_sp.2 hTK]; omega
      exact prime_pow_carry_dvd_choose l m (s + p - k) k hl hm hc1
    · apply dvd_mul_of_dvd_right
      have h1 : p + q - k = p + (q - k) := by omega
      rw [h1]
      have hc2 : M ≤ v + (q - k) % M := by
        by_cases hKw : K ≤ w
        · rw [hsub_q.1 hKw]; omega
        · rw [hsub_q.2 (by omega)]; omega
      exact prime_pow_carry_dvd_choose l m p (q - k) hl hm hc2

/- ### Section 8: Exact Syracuse Odd-Cofactor Recurrence and Reduction of `R3.H2` -/

private theorem aSeq_x_lower (n : Nat) : 7 * 3 ^ n ≤ 2 ^ n * (aSeq n - 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hstep := aSeq_x_step n
    have hge : 3 * (aSeq n - 1) ≤ 2 * (aSeq (n + 1) - 1) := by split at hstep <;> omega
    calc 7 * 3 ^ (n + 1)
        = 3 * (7 * 3 ^ n) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ 3 * (2 ^ n * (aSeq n - 1)) := Nat.mul_le_mul_left 3 ih
      _ = 2 ^ n * (3 * (aSeq n - 1)) := by ac_rfl
      _ ≤ 2 ^ n * (2 * (aSeq (n + 1) - 1)) := Nat.mul_le_mul_left _ hge
      _ = 2 ^ (n + 1) * (aSeq (n + 1) - 1) := by rw [Nat.pow_succ]; ac_rfl

private theorem syracuse_height_ge (k : Nat) :
    21 * 3 ^ evIdx k ≤ 2 ^ evIdx (k + 1) * cof k := by
  have hlow := aSeq_x_lower (evIdx k + 1)
  have hcof := (cof_spec k).1
  have h21 : 21 * 3 ^ evIdx k = 7 * 3 ^ (evIdx k + 1) := by rw [Nat.pow_succ]; ring
  rw [h21]
  calc 7 * 3 ^ (evIdx k + 1)
      ≤ 2 ^ (evIdx k + 1) * (aSeq (evIdx k + 1) - 1) := hlow
    _ = 2 ^ (evIdx k + 1) * (2 ^ (gap k - 1) * cof k) := by rw [hcof]
    _ = 2 ^ (evIdx k + 1 + (gap k - 1)) * cof k := by rw [← Nat.mul_assoc, ← Nat.pow_add]
    _ = 2 ^ evIdx (k + 1) * cof k := by
        have hgp := gap_pos k
        rw [evIdx_succ, show evIdx k + 1 + (gap k - 1) = evIdx k + gap k by omega]

private theorem evIdx_eq_list_sum_gap : ∀ k : Nat,
    evIdx k = ((List.range k).map gap).sum
  | 0 => rfl
  | k + 1 => by
    rw [evIdx_succ, evIdx_eq_list_sum_gap k, List.range_succ, List.map_append,
        list_sum_append_nat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]

/-- **Public Theorem 3 (Exact Syracuse Odd-Cofactor Recurrence and Height Sandwich)**:
For the Antihydra orbit (`a 0 = 8`), there exist strictly increasing even indices `n_k`,
gaps `d_k ≥ 1`, and odd cofactors `u_k` satisfying `2^(d (k+1)) * u (k+1) = 3^(d k) * u k + 1`
and the exact two-sided height sandwich `21 * 3^(n k) ≤ 2^(n (k+1)) * u k < 24 * 3^(n k)`. -/
theorem antihydra_syracuse_cofactor_recurrence :
    ∃ (n d u : ℕ → ℕ),
      n 0 = 0 ∧ d 0 = 1 ∧ u 0 = 11 ∧
      (∀ k, n (k + 1) = n k + d k) ∧
      (∀ k, 1 ≤ d k) ∧
      (∀ k, u k % 2 = 1) ∧
      (∀ k, 2 ^ (d (k + 1)) * u (k + 1) = 3 ^ (d k) * u k + 1) ∧
      (∀ k, 21 * 3 ^ (n k) ≤ 2 ^ (n (k + 1)) * u k ∧ 2 ^ (n (k + 1)) * u k < 24 * 3 ^ (n k)) := by
  refine ⟨evIdx, gap, cof, rfl, by decide, by decide, evIdx_succ, gap_pos,
    fun k => (cof_spec k).2, syracuse_eq, fun k => ⟨syracuse_height_ge k, syracuse_height_lt k⟩⟩

private theorem evIdx_gt_100000_ge3 (N : Nat) (hN : 100000 < N) :
    3 ≤ evCountSeq N := by
  have h4 : evIdx 3 = 4 := by decide
  have hE4 : evCountSeq 4 = 3 := by decide
  have hmono := evCountSeq_mono (show 4 ≤ N by omega)
  omega

private theorem W3_telescope (a : Nat → Nat) : ∀ n : Nat,
    ((List.range n).map (fun i =>
      (if a i % 2 = 0 then 9 else 0) + (if a (i + 1) % 2 = 0 then 6 else 0) +
      (if a (i + 2) % 2 = 0 then 4 else 0) + (if a (i + 3) % 2 = 0 then 8 else 0))).sum +
      (18 * (if a 0 % 2 = 0 then 1 else 0) + 12 * (if a 1 % 2 = 0 then 1 else 0) +
       8 * (if a 2 % 2 = 0 then 1 else 0)) =
    27 * ((List.range n).map (fun i => if a i % 2 = 0 then 1 else 0)).sum +
      (18 * (if a n % 2 = 0 then 1 else 0) + 12 * (if a (n + 1) % 2 = 0 then 1 else 0) +
       8 * (if a (n + 2) % 2 = 0 then 1 else 0)) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, list_sum_append_nat,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        List.map_append, list_sum_append_nat,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have h11 : n + 1 + 1 = n + 2 := rfl
    have h12 : n + 1 + 2 = n + 3 := rfl
    rw [h11, h12]
    by_cases h0 : a n % 2 = 0 <;> by_cases h1 : a (n + 1) % 2 = 0 <;>
      by_cases h2 : a (n + 2) % 2 = 0 <;> by_cases h3 : a (n + 3) % 2 = 0 <;>
      simp only [h0, h1, h2, h3, ↓reduceIte] at ih ⊢ <;> omega

/-- Finite Syracuse odd-cofactor range (`3 ≤ k ≤ 100000`, extending verification to `N ≈ 199924`). -/
def H1 : Prop :=
  ∀ (d u : ℕ → ℕ), d 0 = 1 → u 0 = 11 → (∀ k, 1 ≤ d k) → (∀ k, u k % 2 = 1) →
    (∀ k, 2 ^ (d (k + 1)) * u (k + 1) = 3 ^ (d k) * u k + 1) →
    ∀ k : ℕ, 3 ≤ k → k ≤ 100000 →
      ((List.range k).map d).sum + 5 ≤ 3 * k

/-- Asymptotic Syracuse odd-cofactor range (`100000 < k`). -/
def H2 : Prop :=
  ∀ (d u : ℕ → ℕ), d 0 = 1 → u 0 = 11 → (∀ k, 1 ≤ d k) → (∀ k, u k % 2 = 1) →
    (∀ k, 2 ^ (d (k + 1)) * u (k + 1) = 3 ^ (d k) * u k + 1) →
    ∀ k : ℕ, 100000 < k →
      ((List.range k).map d).sum + 5 ≤ 3 * k

theorem main : H1 → H2 → OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R3.H2 := by
  intro h1 h2 a a0 ha N hN
  have haeq : a = aSeq := funext (aSeq_unique a a0 ha)
  subst haeq
  set k := evCountSeq N
  have hk3 : 3 ≤ k := evIdx_gt_100000_ge3 N hN
  have hd0 : gap 0 = 1 := by decide
  have hu0 : cof 0 = 11 := by decide
  have hsum_bound : ((List.range k).map gap).sum + 5 ≤ 3 * k := by
    by_cases hkle : k ≤ 100000
    · exact h1 gap cof hd0 hu0 gap_pos (fun j => (cof_spec j).2) syracuse_eq k hk3 hkle
    · exact h2 gap cof hd0 hu0 gap_pos (fun j => (cof_spec j).2) syracuse_eq k (by omega)
  rw [← evIdx_eq_list_sum_gap k] at hsum_bound
  have hN_le : N ≤ evIdx k := le_evIdx_evCountSeq N
  have h3E : N + 5 ≤ 3 * k := by omega
  have htel := W3_telescope aSeq N
  rw [← evCountSeq_eq_list_sum N] at htel
  have ha0 : aSeq 0 % 2 = 0 := by decide
  have ha1 : aSeq 1 % 2 = 0 := by decide
  have ha2 : aSeq 2 % 2 = 0 := by decide
  rw [if_pos ha0, if_pos ha1, if_pos ha2] at htel
  omega

end OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R3_H2_R1
