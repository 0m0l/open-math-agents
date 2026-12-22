import OMAStatements.S_oeis_a329073

-- Reduction oeis-a329073.R1 of A329073 (Z.-W. Sun, Conjectures 1 and 2 on T_k(4,1) T_k(1,-1)^2)
-- Credit: @MK-Henry
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Write U_k = T_k(4,1) T_k(1,-1)^2, s(n) for the binary digit sum, and let
--   A(n) = sum_{k<n} (40k+13) (-1)^k 50^(n-1-k) U_k,   B(n) = sum_{k<n} (40k+27) (-6)^(n-1-k) U_k
-- be the integer numerators of a(n) = A(n)/n and b(n) = B(n)/n. This file proves:
--  * The exact power of two (V_two_adic, t_odd, seq_two_adic): T_k(4,1) = 2^(s(k) + (k mod 2)) * odd
--    by the three-term recurrence, T_k(1,-1) is odd, and from A(n+1) = 50 A(n) + (40n+13)(-1)^n U_n,
--    B(n+1) = -6 B(n) + (40n+27) U_n one gets A(n+1) = 2^s(n) * odd and B(n+1) = 2^s(n) * odd.
--    Since s(n-1) = s(n) - 1 + v_2(n), the power of two in n divides A(n) and B(n), and whenever
--    a(n), b(n) are integers they equal 2^(s(n)-1) * odd. So both parity claims of Sun hold, and
--    integrality reduces to the odd part of n (H1, H2).
--  * Positivity of a(n): 0 <= T_k(4,1) <= 6^k (ratios between 2 and 6 by the recurrence) and
--    T_k(1,-1)^2 <= 5^k, because E_k = (T_(k+1) - T_k)^2 + 4 T_k^2 satisfies E_(k+1) <= 5 E_k
--    exactly (with t = T(1,-1): (k+2)(t_(k+2) - t_(k+1)) = (k+1)(t_(k+1) - 5 t_k), and
--    (a - 5b)^2 + 4a^2 = 5((a - b)^2 + 4b^2)). Hence 0 <= U_k <= 30^k, and
--    A(n) > 5 * 10^(n-2) * 3^n * (40n + 73) propagates from n = 12, checked with exact values.
-- What is left: integrality at odd primes (H1 for a(n), H2 for b(n)), the series (H3) and the
-- supercongruences modulo p^2 (H4), all exactly as stated in the conjecture.

namespace OMA.R_oeis_a329073_R1

open OMA.S_oeis_a329073 Polynomial

lemma coeff_quad_mul (b c : ℤ) (G : ℤ[X]) (m : ℕ) :
    ((X ^ 2 + C b * X + C c) * G).coeff (m + 2) =
      G.coeff m + b * G.coeff (m + 1) + c * G.coeff (m + 2) := by
  rw [add_mul, add_mul, coeff_add, coeff_add, coeff_X_pow_mul, mul_assoc, coeff_C_mul, coeff_C_mul,
    coeff_X_mul]

lemma coeff_lin_mul (b : ℤ) (G : ℤ[X]) (m : ℕ) :
    ((C 2 * X ^ 2 + C b * X) * G).coeff (m + 2) = 2 * G.coeff m + b * G.coeff (m + 1) := by
  rw [add_mul, coeff_add, mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul,
    coeff_X_mul]

lemma coeff_X_mul_derivative (G : ℤ[X]) (m : ℕ) :
    (X * derivative G).coeff m = m * G.coeff m := by
  cases m with
  | zero => simp
  | succ k =>
    rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

lemma deriv_quad (b c : ℤ) :
    derivative (X ^ 2 + C b * X + C c : ℤ[X]) = C 2 * X + C b := by
  rw [derivative_add, derivative_add, derivative_X_pow, derivative_C_mul, derivative_X,
    derivative_C]
  norm_num

/-- f^(n+1) = f * f^n, read off at the coefficient of X^(m+2). -/
lemma coeff_up (b c : ℤ) (n m : ℕ) :
    ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)).coeff (m + 2) =
      ((X ^ 2 + C b * X + C c : ℤ[X]) ^ n).coeff m +
        b * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ n).coeff (m + 1) +
        c * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ n).coeff (m + 2) := by
  rw [pow_succ', coeff_quad_mul]

/-- The two neighbours of the central coefficient: [x^n] f^(n+1) = c [x^(n+2)] f^(n+1). -/
lemma coeff_sym1 (b c : ℤ) (n : ℕ) :
    ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)).coeff n =
      c * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)).coeff (n + 2) := by
  have key : (X ^ 2 + C b * X + C c : ℤ[X]) *
      (X * derivative ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1))) =
      C ((n + 1 : ℕ) : ℤ) *
        ((C 2 * X ^ 2 + C b * X) * (X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)) := by
    rw [derivative_pow, deriv_quad, Nat.add_sub_cancel, pow_succ]
    ring
  have h := congrArg (fun p => p.coeff (n + 2)) key
  simp only [coeff_quad_mul, coeff_C_mul, coeff_lin_mul, coeff_X_mul_derivative] at h
  push_cast at h
  have h2 : ((n : ℤ) + 2) * (((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)).coeff n -
      c * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)).coeff (n + 2)) = 0 := by
    linear_combination (-1 : ℤ) * h
  have hn : ((n : ℤ) + 2) ≠ 0 := by positivity
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 hn
  · linarith

/-- (n+1) d f^n = f' (f^(n+1))' - 4 (n+1) f^(n+1) with d = b^2 - 4c, coefficientwise. -/
lemma coeff_down (b c : ℤ) (n m : ℕ) :
    ((n : ℤ) + 1) * (b ^ 2 - 4 * c) * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ n).coeff m =
      (2 * (m : ℤ) - 4 * ((n : ℤ) + 1)) * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)).coeff m +
        b * ((m : ℤ) + 1) * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)).coeff (m + 1) := by
  have key : C (((n : ℤ) + 1) * (b ^ 2 - 4 * c)) * (X ^ 2 + C b * X + C c : ℤ[X]) ^ n =
      C 2 * (X * derivative ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1))) +
        C b * derivative ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)) -
        C (4 * ((n : ℤ) + 1)) * (X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1) := by
    rw [derivative_pow, deriv_quad, Nat.add_sub_cancel, pow_succ]
    simp only [map_mul, map_sub, map_pow, map_add, map_one, map_ofNat, map_natCast, Nat.cast_add,
      Nat.cast_one]
    ring
  have h := congrArg (fun p => p.coeff m) key
  simp only [coeff_C_mul, coeff_add, coeff_sub, coeff_X_mul_derivative, coeff_derivative] at h
  linear_combination h

lemma T_zero (b c : ℤ) : T 0 b c = 1 := by
  simp [T]

lemma T_one (b c : ℤ) : T 1 b c = b := by
  show ((X ^ 2 + C b * X + C c : ℤ[X]) ^ 1).coeff 1 = b
  rw [pow_one, coeff_add, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X_one, coeff_C]
  norm_num

/-- 2 c [x^(n+1)] f^n = T_(n+1) - b T_n. -/
lemma T_half_up (b c : ℤ) (n : ℕ) :
    2 * c * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ n).coeff (n + 1) = T (n + 1) b c - b * T n b c := by
  cases n with
  | zero =>
    rw [T_one, T_zero]
    simp [coeff_one]
  | succ k =>
    have hU := coeff_up b c (k + 1) k
    have hS := coeff_sym1 b c k
    show 2 * c * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (k + 1)).coeff (k + 2) =
      ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (k + 1 + 1)).coeff (k + 2) -
        b * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (k + 1)).coeff (k + 1)
    linear_combination (-1 : ℤ) * hU - hS

/-- 2 [x^n] f^(n+1) = T_(n+2) - b T_(n+1). -/
lemma T_half_low (b c : ℤ) (n : ℕ) :
    2 * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)).coeff n = T (n + 2) b c - b * T (n + 1) b c := by
  have hU := coeff_up b c (n + 1) n
  have hS := coeff_sym1 b c n
  show 2 * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)).coeff n =
    ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1 + 1)).coeff (n + 2) -
      b * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)).coeff (n + 1)
  linear_combination (-1 : ℤ) * hU + hS

/-- The three-term recurrence (n+1) d T_n = (2n+3) b T_(n+1) - (n+2) T_(n+2). -/
lemma T_rec3 (b c : ℤ) (n : ℕ) :
    ((n : ℤ) + 1) * (b ^ 2 - 4 * c) * T n b c =
      (2 * (n : ℤ) + 3) * b * T (n + 1) b c - ((n : ℤ) + 2) * T (n + 2) b c := by
  have hD := coeff_down b c n n
  have hL := T_half_low b c n
  have e0 : T n b c = ((X ^ 2 + C b * X + C c : ℤ[X]) ^ n).coeff n := rfl
  have e1 : T (n + 1) b c = ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)).coeff (n + 1) := rfl
  rw [← e0, ← e1] at hD
  linear_combination hD - ((n : ℤ) + 2) * hL


-- Binary digit sums.

lemma s_double (k : ℕ) : (Nat.digits 2 (2 * k)).sum = (Nat.digits 2 k).sum := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [Nat.digits_def' (by norm_num) (by omega)]
    simp [Nat.mul_mod_right, Nat.mul_div_cancel_left k (by norm_num : 0 < 2)]

lemma s_double_add_one (k : ℕ) :
    (Nat.digits 2 (2 * k + 1)).sum = (Nat.digits 2 k).sum + 1 := by
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  rw [h1, h2, List.sum_cons]
  ring

lemma s_pos : ∀ n : ℕ, 1 ≤ n → 1 ≤ (Nat.digits 2 n).sum := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.even_or_odd n with ⟨q, hq⟩ | ⟨q, hq⟩
    · rw [show n = 2 * q by omega, s_double]
      exact ih q (by omega) (by omega)
    · rw [hq, s_double_add_one]
      omega

/-- For N = 2^k (2q+1): s(N) + k = s(N-1) + 1. -/
lemma s_pred (k q : ℕ) :
    (Nat.digits 2 (2 ^ k * (2 * q + 1))).sum + k =
      (Nat.digits 2 (2 ^ k * (2 * q + 1) - 1)).sum + 1 := by
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, Nat.add_sub_cancel, s_double_add_one, s_double, add_zero]
  | succ k ih =>
    have e1 : 2 ^ (k + 1) * (2 * q + 1) = 2 * (2 ^ k * (2 * q + 1)) := by ring
    have hpos : 0 < 2 ^ k * (2 * q + 1) := Nat.mul_pos (by positivity) (by omega)
    rw [e1]
    generalize 2 ^ k * (2 * q + 1) = N at ih hpos ⊢
    rw [show 2 * N - 1 = 2 * (N - 1) + 1 by omega, s_double_add_one, s_double]
    omega

/-- The digit sum is 1 exactly for the powers of two. -/
lemma s_one_iff : ∀ n : ℕ, (Nat.digits 2 n).sum = 1 ↔ ∃ k : ℕ, n = 2 ^ k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd n with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hn : n = 2 * q := by omega
      rcases Nat.eq_zero_or_pos q with h0 | hpos
      · subst h0
        rw [hn]
        constructor
        · intro h
          simp at h
        · rintro ⟨k, hk⟩
          have h2 : 0 < 2 ^ k := by positivity
          omega
      · rw [hn, s_double, ih q (by omega)]
        constructor
        · rintro ⟨k, hk⟩
          exact ⟨k + 1, by rw [hk, pow_succ]; ring⟩
        · rintro ⟨k, hk⟩
          rcases k with _ | k
          · rw [pow_zero] at hk
            omega
          · rw [pow_succ] at hk
            exact ⟨k, by omega⟩
    · rw [hq, s_double_add_one]
      constructor
      · intro h
        have hq0 : q = 0 := by
          by_contra hne
          have := s_pos q (by omega)
          omega
        exact ⟨0, by rw [hq0]; rfl⟩
      · rintro ⟨k, hk⟩
        rcases k with _ | k
        · rw [pow_zero] at hk
          have hq0 : q = 0 := by omega
          rw [hq0]
          simp
        · rw [pow_succ] at hk
          omega


/-! ## Exact powers of two -/

lemma pow_odd_add {A B : ℤ} {e : ℕ} (hA : ∃ x : ℤ, Odd x ∧ A = 2 ^ e * x)
    (hB : (2 : ℤ) ^ (e + 1) ∣ B) : ∃ x : ℤ, Odd x ∧ A + B = 2 ^ e * x := by
  obtain ⟨x, hx, rfl⟩ := hA
  obtain ⟨y, rfl⟩ := hB
  exact ⟨x + 2 * y, hx.add_even (even_two_mul y), by ring⟩

lemma pow_odd_cancel {d Y x : ℤ} {e : ℕ} (hd : Odd d) (hx : Odd x) (h : d * Y = 2 ^ e * x) :
    ∃ z : ℤ, Odd z ∧ Y = 2 ^ e * z := by
  have hcop : IsCoprime ((2 : ℤ) ^ e) d := by
    apply IsCoprime.pow_left
    obtain ⟨q, rfl⟩ := hd
    exact ⟨-q, 1, by ring⟩
  obtain ⟨z, rfl⟩ := hcop.dvd_of_dvd_mul_left (⟨x, h⟩ : (2 : ℤ) ^ e ∣ d * Y)
  have h2 : d * z = x := by
    apply mul_left_cancel₀ (pow_ne_zero e (two_ne_zero : (2 : ℤ) ≠ 0))
    linear_combination h
  refine ⟨z, ?_, rfl⟩
  rw [← h2] at hx
  exact (Int.odd_mul.mp hx).2

/-- `s(m+1) ≤ s(m) + 1` for the binary digit sum. -/
lemma s_succ_le (m : ℕ) : (Nat.digits 2 (m + 1)).sum ≤ (Nat.digits 2 m).sum + 1 := by
  obtain ⟨j, q, hq, hj⟩ := Nat.exists_eq_two_pow_mul_odd (n := m + 1) (by omega)
  obtain ⟨p, rfl⟩ := hq
  have h := s_pred j p
  rw [← hj, show m + 1 - 1 = m by omega] at h
  omega

/-- `T_n(4,1) = 2^(s(n) + (n mod 2)) * odd`, by the three-term recurrence. -/
lemma V_two_adic : ∀ n : ℕ,
    (∃ x : ℤ, Odd x ∧ T n 4 1 = 2 ^ ((Nat.digits 2 n).sum + n % 2) * x) ∧
    (∃ x : ℤ, Odd x ∧ T (n + 1) 4 1 = 2 ^ ((Nat.digits 2 (n + 1)).sum + (n + 1) % 2) * x) := by
  intro n
  induction n with
  | zero =>
    refine ⟨⟨1, odd_one, ?_⟩, ⟨1, odd_one, ?_⟩⟩
    · rw [T_zero]; simp
    · rw [T_one]; norm_num
  | succ n ih =>
    obtain ⟨⟨x0, hx0, h0⟩, ⟨x1, hx1, h1⟩⟩ := ih
    refine ⟨⟨x1, hx1, h1⟩, ?_⟩
    have hr := T_rec3 4 1 n
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · -- n = 2m: the term with T_(2m) decides.
      obtain ⟨j, q, hq, hj⟩ := Nat.exists_eq_two_pow_mul_odd (n := m + 1) (by omega)
      obtain ⟨p, rfl⟩ := hq
      have hp := s_pred j p
      rw [← hj, show m + 1 - 1 = m by omega] at hp
      have hjZ : (m : ℤ) + 1 = 2 ^ j * (2 * (p : ℤ) + 1) := by exact_mod_cast hj
      rw [s_double, show 2 * m % 2 = 0 by omega, add_zero] at h0
      rw [s_double_add_one, show (2 * m + 1) % 2 = 1 by omega] at h1
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, s_double,
        show 2 * (m + 1) % 2 = 0 by omega, add_zero]
      rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring] at hr
      push_cast at hr
      generalize (Nat.digits 2 m).sum = A at h0 h1 hp
      generalize (Nat.digits 2 (m + 1)).sum = B at hp ⊢
      generalize T (2 * m) 4 1 = T0 at h0 hr
      generalize T (2 * m + 1) 4 1 = T1 at h1 hr
      generalize T (2 * (m + 1)) 4 1 = T2 at hr ⊢
      have he : (2 : ℤ) ^ (A + 1 + 1) = 2 * 2 ^ j * 2 ^ B := by
        rw [show (2 : ℤ) * 2 ^ j * 2 ^ B = 2 ^ (1 + j + B) by rw [pow_add, pow_add, pow_one]]
        congr 1; omega
      have he0 : (2 : ℤ) ^ (A + 1 + 1) = 4 * 2 ^ A := by
        rw [pow_add, pow_add]; ring
      have hmain : (2 * 2 ^ j) * ((2 * (p : ℤ) + 1) * T2) =
          (2 * 2 ^ j) * (2 ^ B * (4 * (4 * (m : ℤ) + 3) * x1 - 3 * (2 * (m : ℤ) + 1) * x0)) := by
        have hT2 : (2 * (m : ℤ) + 2) * T2 =
            (4 * (m : ℤ) + 3) * 4 * T1 - (2 * (m : ℤ) + 1) * 12 * T0 := by
          linear_combination hr
        rw [h1, h0] at hT2
        linear_combination (-2 : ℤ) * T2 * hjZ + hT2 +
          (4 * (4 * (m : ℤ) + 3) * x1 - 3 * (2 * (m : ℤ) + 1) * x0) * he +
          3 * (2 * (m : ℤ) + 1) * x0 * he0
      have h3 := mul_left_cancel₀ (by positivity) hmain
      have ho : Odd (3 * (2 * (m : ℤ) + 1) * x0) :=
        (Odd.mul (⟨1, by norm_num⟩ : Odd (3 : ℤ)) ⟨m, rfl⟩).mul hx0
      have hev : Even (4 * (4 * (m : ℤ) + 3) * x1) := ⟨2 * (4 * (m : ℤ) + 3) * x1, by ring⟩
      exact pow_odd_cancel (d := 2 * (p : ℤ) + 1) ⟨p, rfl⟩ (hev.sub_odd ho) h3
    · -- n = 2m+1: the term with T_(2m+2) decides.
      obtain ⟨j, q, hq, hj⟩ := Nat.exists_eq_two_pow_mul_odd (n := m + 1) (by omega)
      obtain ⟨p, rfl⟩ := hq
      have hp := s_pred j p
      rw [← hj, show m + 1 - 1 = m by omega] at hp
      have hjZ : (m : ℤ) + 1 = 2 ^ j * (2 * (p : ℤ) + 1) := by exact_mod_cast hj
      rw [s_double_add_one, show (2 * m + 1) % 2 = 1 by omega] at h0
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, s_double,
        show 2 * (m + 1) % 2 = 0 by omega, add_zero] at h1
      rw [show 2 * m + 1 + 1 + 1 = 2 * (m + 1) + 1 by ring, s_double_add_one,
        show (2 * (m + 1) + 1) % 2 = 1 by omega]
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring,
        show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring] at hr
      push_cast at hr
      generalize (Nat.digits 2 m).sum = A at h0 hp
      generalize (Nat.digits 2 (m + 1)).sum = B at h1 hp ⊢
      generalize T (2 * m + 1) 4 1 = T0 at h0 hr
      generalize T (2 * (m + 1)) 4 1 = T1 at h1 hr
      generalize T (2 * (m + 1) + 1) 4 1 = T2 at hr ⊢
      have he : (2 : ℤ) ^ j * 2 ^ (A + 1 + 1) * 8 = 2 ^ (B + 1 + 1) * 2 ^ (2 * j + 2) := by
        rw [show (8 : ℤ) = 2 ^ 3 by norm_num, ← pow_add, ← pow_add, ← pow_add]
        congr 1; omega
      have hT2 : (2 * (m : ℤ) + 3) * T2 =
          (4 * (m : ℤ) + 5) * 4 * T1 - (2 * (m : ℤ) + 2) * 12 * T0 := by
        linear_combination hr
      rw [h1, h0] at hT2
      have hmain : (2 * (m : ℤ) + 3) * T2 = 2 ^ (B + 1 + 1) *
          ((4 * (m : ℤ) + 5) * x1 - 3 * (2 * (p : ℤ) + 1) * x0 * 2 ^ (2 * j + 2)) := by
        have hpw : (2 : ℤ) ^ (B + 1 + 1) = 4 * 2 ^ B := by rw [pow_add, pow_add]; ring
        linear_combination hT2 - (4 * (m : ℤ) + 5) * x1 * hpw -
          24 * 2 ^ (A + 1 + 1) * x0 * hjZ - 3 * (2 * (p : ℤ) + 1) * x0 * he
      have ho : Odd ((4 * (m : ℤ) + 5) * x1) := Odd.mul ⟨2 * m + 2, by ring⟩ hx1
      have hev : Even (3 * (2 * (p : ℤ) + 1) * x0 * 2 ^ (2 * j + 2)) :=
        ⟨3 * (2 * (p : ℤ) + 1) * x0 * 2 ^ (2 * j + 1), by ring⟩
      exact pow_odd_cancel (d := 2 * (m : ℤ) + 3) ⟨m + 1, by ring⟩ (ho.sub_even hev) hmain

/-- `T_n(1,-1)` is odd: `T_(n+1) - T_n = -2 [x^(n+1)] (x^2 + x - 1)^n`. -/
lemma t_odd : ∀ n : ℕ, Odd (T n 1 (-1)) := by
  intro n
  induction n with
  | zero => rw [T_zero]; exact odd_one
  | succ n ih =>
    have h := T_half_up 1 (-1) n
    have e : T (n + 1) 1 (-1) = T n 1 (-1) +
        2 * (-((X ^ 2 + C 1 * X + C (-1) : ℤ[X]) ^ n).coeff (n + 1)) := by
      linear_combination (-1 : ℤ) * h
    rw [e]
    exact ih.add_even (even_two_mul _)

lemma U_two_adic (n : ℕ) :
    ∃ x : ℤ, Odd x ∧ U n = 2 ^ ((Nat.digits 2 n).sum + n % 2) * x := by
  obtain ⟨x, hx, h⟩ := (V_two_adic n).1
  refine ⟨x * T n 1 (-1) ^ 2, hx.mul ((t_odd n).pow), ?_⟩
  rw [U, h]; ring

lemma U_zero : U 0 = 1 := by
  rw [U, T_zero, T_zero]; norm_num

/-- A sum `S(n+1) = 2 c S(n) + w(n) U(n)` with `c`, `w(n)` odd is `2^s(n)` times an odd number. -/
lemma seq_two_adic (S w : ℕ → ℤ) (c : ℤ) (hc : Odd c) (hw : ∀ n, Odd (w n))
    (h0 : S 0 = 0) (hS : ∀ n, S (n + 1) = 2 * c * S n + w n * U n) :
    ∀ n, ∃ x : ℤ, Odd x ∧ S (n + 1) = 2 ^ (Nat.digits 2 n).sum * x := by
  intro n
  induction n with
  | zero =>
    refine ⟨w 0, hw 0, ?_⟩
    rw [hS, h0, U_zero]; simp
  | succ n ih =>
    obtain ⟨x, hx, hxS⟩ := ih
    obtain ⟨y, hy, hyU⟩ := U_two_adic (n + 1)
    rw [hS (n + 1), hxS, hyU]
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · -- n = 2m: the old sum decides
      rw [s_double] at hxS ⊢
      rw [s_double_add_one, show (2 * m + 1) % 2 = 1 by omega]
      have := pow_odd_add (A := 2 * c * (2 ^ (Nat.digits 2 m).sum * x))
        (B := w (2 * m + 1) * (2 ^ ((Nat.digits 2 m).sum + 1 + 1) * y))
        (e := (Nat.digits 2 m).sum + 1) ⟨c * x, hc.mul hx, by ring⟩
        ⟨w (2 * m + 1) * y, by ring⟩
      exact this
    · -- n = 2m+1: the new term decides
      have hle := s_succ_le m
      rw [s_double_add_one] at hxS ⊢
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, s_double, show 2 * (m + 1) % 2 = 0 by omega,
        add_zero]
      rw [add_comm]
      apply pow_odd_add ⟨w (2 * (m + 1)) * y, (hw _).mul hy, by ring⟩
      refine ⟨2 ^ ((Nat.digits 2 m).sum + 1 - (Nat.digits 2 (m + 1)).sum) * c * x, ?_⟩
      have e : (Nat.digits 2 m).sum + 1 + 1 =
          ((Nat.digits 2 (m + 1)).sum + 1) + ((Nat.digits 2 m).sum + 1 - (Nat.digits 2 (m + 1)).sum) := by
        omega
      rw [show 2 * c * (2 ^ ((Nat.digits 2 m).sum + 1) * x) =
        2 ^ ((Nat.digits 2 m).sum + 1 + 1) * c * x by ring, e, pow_add]
      ring

/-- From the exact power of two in `S(n)`: the power of two in `n` divides `S(n)`, and
`S(n) = n m` forces `m = 2^(s(n)-1) * odd`. -/
lemma two_part (S : ℕ → ℤ) (hS : ∀ n, ∃ x : ℤ, Odd x ∧ S (n + 1) = 2 ^ (Nat.digits 2 n).sum * x)
    (n : ℕ) (hn : 0 < n) : ∃ j p : ℕ, n = 2 ^ j * (2 * p + 1) ∧
      ∃ x : ℤ, Odd x ∧ S n = 2 ^ j * (2 ^ ((Nat.digits 2 n).sum - 1) * x) := by
  obtain ⟨j, q, hq, hj⟩ := Nat.exists_eq_two_pow_mul_odd (n := n) (by omega)
  obtain ⟨p, rfl⟩ := hq
  have hs := s_pred j p
  rw [← hj] at hs
  have hpos := s_pos n (by omega)
  obtain ⟨x, hx, h⟩ := hS (n - 1)
  rw [show n - 1 + 1 = n by omega] at h
  refine ⟨j, p, hj, x, hx, ?_⟩
  rw [h, ← mul_assoc, ← pow_add]
  congr 2
  omega

lemma int_of_two_part (S : ℕ → ℤ)
    (hS : ∀ n, ∃ x : ℤ, Odd x ∧ S (n + 1) = 2 ^ (Nat.digits 2 n).sum * x)
    (hodd : ∀ n m : ℕ, 0 < n → Odd m → m ∣ n → (m : ℤ) ∣ S n) (n : ℕ) (hn : 0 < n) :
    (n : ℤ) ∣ S n := by
  obtain ⟨j, p, hj, x, hx, h⟩ := two_part S hS n hn
  have h2 : (2 : ℤ) ^ j ∣ S n := ⟨_, h⟩
  have hm := hodd n (2 * p + 1) hn ⟨p, rfl⟩ ⟨2 ^ j, by rw [hj]; ring⟩
  have hcop : IsCoprime ((2 : ℤ) ^ j) ((2 * p + 1 : ℕ) : ℤ) := by
    apply IsCoprime.pow_left
    push_cast
    exact ⟨-(p : ℤ), 1, by ring⟩
  have e : (n : ℤ) = 2 ^ j * ((2 * p + 1 : ℕ) : ℤ) := by rw [hj]; push_cast; ring
  rw [e]
  exact hcop.mul_dvd h2 hm

lemma parity_of_two_part (S : ℕ → ℤ)
    (hS : ∀ n, ∃ x : ℤ, Odd x ∧ S (n + 1) = 2 ^ (Nat.digits 2 n).sum * x)
    (n : ℕ) (hn : 0 < n) (m : ℤ) (hm : S n = n * m) : Odd m ↔ ∃ j : ℕ, n = 2 ^ j := by
  obtain ⟨j, p, hj, x, hx, h⟩ := two_part S hS n hn
  have e : (n : ℤ) = 2 ^ j * (2 * (p : ℤ) + 1) := by rw [hj]; push_cast; ring
  rw [hm, e] at h
  have h' : (2 * (p : ℤ) + 1) * m = 2 ^ ((Nat.digits 2 n).sum - 1) * x := by
    apply mul_left_cancel₀ (pow_ne_zero j (two_ne_zero : (2 : ℤ) ≠ 0))
    linear_combination h
  obtain ⟨z, hz, rfl⟩ := pow_odd_cancel (d := 2 * (p : ℤ) + 1) ⟨p, rfl⟩ hx h'
  rw [← s_one_iff]
  have hpos := s_pos n hn
  constructor
  · intro ho
    by_contra hne
    have : (Nat.digits 2 n).sum - 1 = ((Nat.digits 2 n).sum - 2) + 1 := by omega
    rw [this, pow_succ] at ho
    have hev : Even ((2 : ℤ) ^ ((Nat.digits 2 n).sum - 2) * 2 * z) :=
      ⟨2 ^ ((Nat.digits 2 n).sum - 2) * z, by ring⟩
    exact (Int.not_even_iff_odd.mpr ho) hev
  · intro h1
    rw [h1]; simpa using hz

/-! ## Size: `0 ≤ T_n(4,1) ≤ 6^n` and `T_n(1,-1)^2 ≤ 5^n` -/

lemma V_ratio : ∀ n : ℕ, 0 ≤ 2 * T n 4 1 ∧ 2 * T n 4 1 ≤ T (n + 1) 4 1 ∧
    T (n + 1) 4 1 ≤ 6 * T n 4 1 := by
  intro n
  induction n with
  | zero => rw [T_zero, T_one]; norm_num
  | succ n ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have hr := T_rec3 4 1 n
    rw [show n + 1 + 1 = n + 2 by ring]
    generalize T n 4 1 = T0 at h0 h1 h2 hr
    generalize T (n + 1) 4 1 = T1 at h0 h1 h2 hr
    generalize T (n + 2) 4 1 = T2 at hr
    have hn : (0 : ℤ) ≤ n := by positivity
    refine ⟨by linarith, ?_, ?_⟩
    · have : ((n : ℤ) + 2) * (2 * T1) ≤ ((n : ℤ) + 2) * T2 := by
        nlinarith [mul_le_mul_of_nonneg_left h1 hn]
      exact le_of_mul_le_mul_left this (by positivity)
    · have : ((n : ℤ) + 2) * T2 ≤ ((n : ℤ) + 2) * (6 * T1) := by
        nlinarith [mul_le_mul_of_nonneg_left h2 hn]
      exact le_of_mul_le_mul_left this (by positivity)

lemma V_bound : ∀ n : ℕ, 0 ≤ T n 4 1 ∧ T n 4 1 ≤ 6 ^ n := by
  intro n
  induction n with
  | zero => rw [T_zero]; norm_num
  | succ n ih =>
    obtain ⟨h0, h1, h2⟩ := V_ratio n
    refine ⟨by linarith, ?_⟩
    rw [pow_succ]
    linarith [ih.2]

lemma t_energy : ∀ n : ℕ,
    (T (n + 1) 1 (-1) - T n 1 (-1)) ^ 2 + 4 * T n 1 (-1) ^ 2 ≤ 4 * 5 ^ n := by
  intro n
  induction n with
  | zero => rw [T_zero, T_one]; norm_num
  | succ n ih =>
    have hr := T_rec3 1 (-1) n
    rw [show n + 1 + 1 = n + 2 by ring]
    generalize T n 1 (-1) = t0 at ih hr
    generalize T (n + 1) 1 (-1) = t1 at ih hr
    generalize T (n + 2) 1 (-1) = t2 at hr
    have hD : ((n : ℤ) + 2) * (t2 - t1) = ((n : ℤ) + 1) * (t1 - 5 * t0) := by
      linear_combination hr
    have key : ((n : ℤ) + 2) ^ 2 * ((t2 - t1) ^ 2 + 4 * t1 ^ 2) ≤
        ((n : ℤ) + 2) ^ 2 * (5 * ((t1 - t0) ^ 2 + 4 * t0 ^ 2)) := by
      have e1 : ((n : ℤ) + 2) ^ 2 * ((t2 - t1) ^ 2 + 4 * t1 ^ 2) =
          (((n : ℤ) + 1) * (t1 - 5 * t0)) ^ 2 + 4 * ((n : ℤ) + 2) ^ 2 * t1 ^ 2 := by
        rw [← hD]; ring
      have e2 : ((n : ℤ) + 2) ^ 2 * (5 * ((t1 - t0) ^ 2 + 4 * t0 ^ 2)) =
          ((n : ℤ) + 2) ^ 2 * (t1 - 5 * t0) ^ 2 + 4 * ((n : ℤ) + 2) ^ 2 * t1 ^ 2 := by ring
      rw [e1, e2]
      have hn : (0 : ℤ) ≤ n := by positivity
      nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ 2 * n + 3) (sq_nonneg (t1 - 5 * t0))]
    have := le_of_mul_le_mul_left key (by positivity)
    have h5 : (5 : ℤ) ^ (n + 1) = 5 ^ n * 5 := pow_succ 5 n
    linarith

lemma t_sq_bound (n : ℕ) : T n 1 (-1) ^ 2 ≤ 5 ^ n := by
  have := t_energy n
  nlinarith [sq_nonneg (T (n + 1) 1 (-1) - T n 1 (-1))]

lemma U_bound (n : ℕ) : 0 ≤ U n ∧ U n ≤ 30 ^ n := by
  obtain ⟨h0, h1⟩ := V_bound n
  have h2 := t_sq_bound n
  have h3 : 0 ≤ T n 1 (-1) ^ 2 := sq_nonneg _
  refine ⟨by rw [U]; positivity, ?_⟩
  rw [U, show (30 : ℤ) ^ n = 6 ^ n * 5 ^ n by rw [← mul_pow]; norm_num]
  exact mul_le_mul h1 h2 h3 (by positivity)

/-! ## The numerators -/

lemma sum_step (q : ℤ) (f g : ℕ → ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), f k * q ^ (n + 1 - 1 - k) * g k =
      q * ∑ k ∈ Finset.range n, f k * q ^ (n - 1 - k) * g k + f n * g n := by
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [show n + 1 - 1 - k = (n - 1 - k) + 1 by omega, pow_succ]
    ring
  · simp

lemma V_vals :
    T 0 4 1 = 1 ∧
    T 1 4 1 = 4 ∧
    T 2 4 1 = 18 ∧
    T 3 4 1 = 88 ∧
    T 4 4 1 = 454 ∧
    T 5 4 1 = 2424 ∧
    T 6 4 1 = 13236 ∧
    T 7 4 1 = 73392 ∧
    T 8 4 1 = 411462 ∧
    T 9 4 1 = 2325976 ∧
    T 10 4 1 = 13233628 ∧
    T 11 4 1 = 75682512 := by
  have v0 : T 0 4 1 = 1 := T_zero _ _
  have v1 : T 1 4 1 = 4 := T_one _ _
  have v2 : T 2 4 1 = 18 := by
    have h := T_rec3 4 1 0
    norm_num [v0, v1] at h
    linarith
  have v3 : T 3 4 1 = 88 := by
    have h := T_rec3 4 1 1
    norm_num [v1, v2] at h
    linarith
  have v4 : T 4 4 1 = 454 := by
    have h := T_rec3 4 1 2
    norm_num [v2, v3] at h
    linarith
  have v5 : T 5 4 1 = 2424 := by
    have h := T_rec3 4 1 3
    norm_num [v3, v4] at h
    linarith
  have v6 : T 6 4 1 = 13236 := by
    have h := T_rec3 4 1 4
    norm_num [v4, v5] at h
    linarith
  have v7 : T 7 4 1 = 73392 := by
    have h := T_rec3 4 1 5
    norm_num [v5, v6] at h
    linarith
  have v8 : T 8 4 1 = 411462 := by
    have h := T_rec3 4 1 6
    norm_num [v6, v7] at h
    linarith
  have v9 : T 9 4 1 = 2325976 := by
    have h := T_rec3 4 1 7
    norm_num [v7, v8] at h
    linarith
  have v10 : T 10 4 1 = 13233628 := by
    have h := T_rec3 4 1 8
    norm_num [v8, v9] at h
    linarith
  have v11 : T 11 4 1 = 75682512 := by
    have h := T_rec3 4 1 9
    norm_num [v9, v10] at h
    linarith
  exact ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11⟩

lemma t_vals :
    T 0 1 (-1) = 1 ∧
    T 1 1 (-1) = 1 ∧
    T 2 1 (-1) = -1 ∧
    T 3 1 (-1) = -5 ∧
    T 4 1 (-1) = -5 ∧
    T 5 1 (-1) = 11 ∧
    T 6 1 (-1) = 41 ∧
    T 7 1 (-1) = 29 ∧
    T 8 1 (-1) = -125 ∧
    T 9 1 (-1) = -365 ∧
    T 10 1 (-1) = -131 ∧
    T 11 1 (-1) = 1409 := by
  have v0 : T 0 1 (-1) = 1 := T_zero _ _
  have v1 : T 1 1 (-1) = 1 := T_one _ _
  have v2 : T 2 1 (-1) = -1 := by
    have h := T_rec3 1 (-1) 0
    norm_num [v0, v1] at h
    linarith
  have v3 : T 3 1 (-1) = -5 := by
    have h := T_rec3 1 (-1) 1
    norm_num [v1, v2] at h
    linarith
  have v4 : T 4 1 (-1) = -5 := by
    have h := T_rec3 1 (-1) 2
    norm_num [v2, v3] at h
    linarith
  have v5 : T 5 1 (-1) = 11 := by
    have h := T_rec3 1 (-1) 3
    norm_num [v3, v4] at h
    linarith
  have v6 : T 6 1 (-1) = 41 := by
    have h := T_rec3 1 (-1) 4
    norm_num [v4, v5] at h
    linarith
  have v7 : T 7 1 (-1) = 29 := by
    have h := T_rec3 1 (-1) 5
    norm_num [v5, v6] at h
    linarith
  have v8 : T 8 1 (-1) = -125 := by
    have h := T_rec3 1 (-1) 6
    norm_num [v6, v7] at h
    linarith
  have v9 : T 9 1 (-1) = -365 := by
    have h := T_rec3 1 (-1) 7
    norm_num [v7, v8] at h
    linarith
  have v10 : T 10 1 (-1) = -131 := by
    have h := T_rec3 1 (-1) 8
    norm_num [v8, v9] at h
    linarith
  have v11 : T 11 1 (-1) = 1409 := by
    have h := T_rec3 1 (-1) 9
    norm_num [v9, v10] at h
    linarith
  exact ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11⟩

lemma U_vals :
    U 0 = 1 ∧
    U 1 = 4 ∧
    U 2 = 18 ∧
    U 3 = 2200 ∧
    U 4 = 11350 ∧
    U 5 = 293304 ∧
    U 6 = 22249716 ∧
    U 7 = 61722672 ∧
    U 8 = 6429093750 ∧
    U 9 = 309878152600 ∧
    U 10 = 227102290108 ∧
    U 11 = 150251053105872 := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11⟩ := V_vals
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11⟩ := t_vals
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [U, v0, w0, v1, w1, v2, w2, v3, w3, v4, w4, v5, w5, v6, w6, v7, w7, v8, w8, v9, w9, v10, w10, v11, w11] <;> norm_num

/-- The numerator of `a(n)` is positive: `A(n) > 5 * 10^(n-2) * 3^n * (40n + 73)` from `n = 12` on,
because `A(n+1) = 50 A(n) + (40n+13)(-1)^n U_n` and `0 <= U_n <= 30^n`. -/
lemma A_pos (S : ℕ → ℤ) (h0 : S 0 = 0)
    (hS : ∀ n, S (n + 1) = 50 * S n + (40 * (n : ℤ) + 13) * (-1) ^ n * U n) :
    ∀ n, 0 < n → 0 < S n := by
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11⟩ := U_vals
  have s0 := h0
  have s1 : S 1 = 13 := by
    have h := hS 0
    norm_num [s0, u0] at h
    exact h
  have s2 : S 2 = 438 := by
    have h := hS 1
    norm_num [s1, u1] at h
    exact h
  have s3 : S 3 = 23574 := by
    have h := hS 2
    norm_num [s2, u2] at h
    exact h
  have s4 : S 4 = 886100 := by
    have h := hS 3
    norm_num [s3, u3] at h
    exact h
  have s5 : S 5 = 46268550 := by
    have h := hS 4
    norm_num [s4, u4] at h
    exact h
  have s6 : S 6 = 2250953748 := by
    have h := hS 5
    norm_num [s5, u5] at h
    exact h
  have s7 : S 7 = 118176865548 := by
    have h := hS 6
    norm_num [s6, u6] at h
    exact h
  have s8 : S 8 = 5890758534504 := by
    have h := hS 7
    norm_num [s7, u7] at h
    exact h
  have s9 : S 9 = 296678814943950 := by
    have h := hS 8
    norm_num [s8, u8] at h
    exact h
  have s10 : S 10 = 14718356196277700 := by
    have h := hS 9
    norm_num [s9, u9] at h
    exact h
  have s11 : S 11 = 736011603059699604 := by
    have h := hS 10
    norm_num [s10, u10] at h
    exact h
  have s12 : S 12 = 36732516425928020184 := by
    have h := hS 11
    norm_num [s11, u11] at h
    exact h
  have margin : ∀ m : ℕ,
      5 * 10 ^ (m + 10) * 3 ^ (m + 12) * (40 * ((m : ℤ) + 12) + 73) < S (m + 12) := by
    intro m
    induction m with
    | zero => norm_num [s12]
    | succ m ih =>
      have hs := hS (m + 12)
      obtain ⟨hu0, hu1⟩ := U_bound (m + 12)
      have hc : (0 : ℤ) ≤ 40 * ((m + 12 : ℕ) : ℤ) + 13 := by positivity
      have hterm : -((40 * ((m + 12 : ℕ) : ℤ) + 13) * 30 ^ (m + 12)) ≤
          (40 * ((m + 12 : ℕ) : ℤ) + 13) * (-1) ^ (m + 12) * U (m + 12) := by
        rcases neg_one_pow_eq_or ℤ (m + 12) with h | h <;> rw [h]
        · nlinarith [mul_nonneg hc hu0, mul_nonneg hc (by positivity : (0 : ℤ) ≤ 30 ^ (m + 12))]
        · nlinarith [mul_le_mul_of_nonneg_left hu1 hc]
      have e30 : (30 : ℤ) ^ (m + 12) = 3 ^ (m + 12) * 10 ^ (m + 12) := by
        rw [← mul_pow]; norm_num
      have key : 5 * 10 ^ (m + 1 + 10) * 3 ^ (m + 1 + 12) * (40 * (((m + 1 : ℕ) : ℤ) + 12) + 73) =
          50 * (5 * 10 ^ (m + 10) * 3 ^ (m + 12) * (40 * ((m : ℤ) + 12) + 73)) -
            (40 * ((m + 12 : ℕ) : ℤ) + 13) * 30 ^ (m + 12) := by
        rw [e30]; push_cast; ring
      rw [key, show m + 1 + 12 = m + 12 + 1 by ring, hs]
      linarith
  intro n hn
  by_cases hsmall : n < 12
  · interval_cases n <;> norm_num [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
    have := margin m
    have : (0 : ℤ) ≤ 5 * 10 ^ (m + 10) * 3 ^ (m + 12) * (40 * ((m : ℤ) + 12) + 73) := by positivity
    linarith


lemma A_step (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (40 * (k : ℤ) + 13) * (-1) ^ k * 50 ^ (n + 1 - 1 - k) * U k =
      50 * ∑ k ∈ Finset.range n, (40 * (k : ℤ) + 13) * (-1) ^ k * 50 ^ (n - 1 - k) * U k +
        (40 * (n : ℤ) + 13) * (-1) ^ n * U n :=
  sum_step 50 (fun k => (40 * (k : ℤ) + 13) * (-1) ^ k) U n

lemma B_step (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (40 * (k : ℤ) + 27) * (-6) ^ (n + 1 - 1 - k) * U k =
      -6 * ∑ k ∈ Finset.range n, (40 * (k : ℤ) + 27) * (-6) ^ (n - 1 - k) * U k +
        (40 * (n : ℤ) + 27) * U n :=
  sum_step (-6) (fun k => 40 * (k : ℤ) + 27) U n

/-! ## The hypotheses -/

/-- Integrality of `a(n)` at the odd primes: every odd divisor of `n` divides the numerator.
(The power of two in `n` divides it by `seq_two_adic`.) -/
def H1 : Prop :=
  ∀ n m : ℕ, 0 < n → Odd m → m ∣ n →
    (m : ℤ) ∣ ∑ k ∈ Finset.range n, (40 * (k : ℤ) + 13) * (-1) ^ k * 50 ^ (n - 1 - k) * U k

/-- Integrality of `b(n)` at the odd primes. -/
def H2 : Prop :=
  ∀ n m : ℕ, 0 < n → Odd m → m ∣ n →
    (m : ℤ) ∣ ∑ k ∈ Finset.range n, (40 * (k : ℤ) + 27) * (-6) ^ (n - 1 - k) * U k

/-- Sun's series for `1/π` (Conjecture 1 (i)). -/
def H3 : Prop :=
  HasSum (fun k : ℕ => (40 * (k : ℝ) + 13) / (-50 : ℝ) ^ k * (U k : ℝ))
    (55 * Real.sqrt 15 / (9 * Real.pi))

/-- The supercongruences modulo `p^2` (Conjectures 1 (ii) and 2 (ii)). -/
def H4 : Prop :=
  (∀ p : ℕ, p.Prime → 5 < p →
      CongSq (S1 40 13 (-50) p)
        ((p : ℚ) / 3 * (12 + 5 * (jacobiSym 3 p : ℚ) + 22 * (jacobiSym p 15 : ℚ))) p ∧
      (jacobiSym (-5) p = -1 → CongSq (S0 (-50) p) 0 p) ∧
      (∀ x y : ℤ, (p % 20 = 1 ∨ p % 20 = 9) → (p : ℤ) = x ^ 2 + 5 * y ^ 2 →
        CongSq (S0 (-50) p) (4 * (x : ℚ) ^ 2 - 2 * p) p) ∧
      (∀ x y : ℤ, (p % 20 = 3 ∨ p % 20 = 7) → 2 * (p : ℤ) = x ^ 2 + 5 * y ^ 2 →
        CongSq (S0 (-50) p) (2 * (x : ℚ) ^ 2 - 2 * p) p)) ∧
    (∀ p : ℕ, p.Prime → 3 < p →
      CongSq (S1 40 27 (-6) p)
        ((p : ℚ) / 9 * (55 * (jacobiSym (-5) p : ℚ) + 198 * (jacobiSym 3 p : ℚ) - 10)) p ∧
      (jacobiSym (-5) p = -1 → CongSq (S0 (-6) p) 0 p) ∧
      (∀ x y : ℤ, (p % 20 = 1 ∨ p % 20 = 9) → (p : ℤ) = x ^ 2 + 5 * y ^ 2 →
        CongSq (S0 (-6) p) ((jacobiSym p 3 : ℚ) * (4 * (x : ℚ) ^ 2 - 2 * p)) p) ∧
      (∀ x y : ℤ, (p % 20 = 3 ∨ p % 20 = 7) → 2 * (p : ℤ) = x ^ 2 + 5 * y ^ 2 →
        CongSq (S0 (-6) p) ((jacobiSym p 3 : ℚ) * (2 * p - 2 * (x : ℚ) ^ 2)) p))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a329073.main := by
  intro h1 h2 h3 h4
  set SA : ℕ → ℤ := fun n =>
    ∑ k ∈ Finset.range n, (40 * (k : ℤ) + 13) * (-1) ^ k * 50 ^ (n - 1 - k) * U k with hSA
  set SB : ℕ → ℤ := fun n =>
    ∑ k ∈ Finset.range n, (40 * (k : ℤ) + 27) * (-6) ^ (n - 1 - k) * U k with hSB
  have hA0 : SA 0 = 0 := by simp [SA]
  have hB0 : SB 0 = 0 := by simp [SB]
  have hArec : ∀ n, SA (n + 1) = 50 * SA n + (40 * (n : ℤ) + 13) * (-1) ^ n * U n :=
    fun n => A_step n
  have hBrec : ∀ n, SB (n + 1) = -6 * SB n + (40 * (n : ℤ) + 27) * U n :=
    fun n => B_step n
  have hA2 := seq_two_adic SA (fun n => (40 * (n : ℤ) + 13) * (-1) ^ n) 25 ⟨12, by norm_num⟩
    (fun n => Odd.mul ⟨20 * n + 6, by ring⟩ ((Odd.neg odd_one).pow)) hA0
    (fun n => by rw [hArec n]; ring)
  have hB2 := seq_two_adic SB (fun n => 40 * (n : ℤ) + 27) (-3) ⟨-2, by norm_num⟩
    (fun n => ⟨20 * n + 13, by ring⟩) hB0 (fun n => by rw [hBrec n]; ring)
  have ha : ∀ n : ℕ, a n = (1 / (n : ℚ)) * (SA n : ℚ) := by
    intro n; simp only [a, SA]; push_cast; rfl
  have hb : ∀ n : ℕ, b n = (1 / (n : ℚ)) * (SB n : ℚ) := by
    intro n; simp only [b, SB]; push_cast; rfl
  -- `a n = m` (or `b n = m`) means `S n = n * m`
  have hval : ∀ (S : ℕ → ℤ) (n : ℕ) (m : ℤ), 0 < n →
      ((1 / (n : ℚ)) * (S n : ℚ) = m ↔ S n = n * m) := by
    intro S n m hn
    have hn' : (n : ℚ) ≠ 0 := by positivity
    constructor
    · intro h
      have : (S n : ℚ) = (n : ℚ) * m := by field_simp at h; linarith
      exact_mod_cast this
    · intro h
      rw [h]; push_cast; field_simp
  refine ⟨?_, ?_, h3, h4.1, ?_, ?_, h4.2⟩
  · intro n hn
    obtain ⟨q, hq⟩ := int_of_two_part SA hA2 h1 n hn
    have hpos := A_pos SA hA0 hArec n hn
    have hq0 : 0 < q := by
      rw [hq] at hpos
      have : (0 : ℤ) < n := by exact_mod_cast hn
      exact pos_of_mul_pos_right hpos this.le
    refine ⟨q.toNat, by omega, ?_⟩
    have hc : ((q.toNat : ℕ) : ℚ) = ((q : ℤ) : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hq0.le
    rw [ha, hc, hval SA n q hn]
    exact hq
  · intro n hn m hm
    rw [ha, hval SA n m hn] at hm
    exact parity_of_two_part SA hA2 n hn m hm
  · intro n hn
    obtain ⟨q, hq⟩ := int_of_two_part SB hB2 h2 n hn
    exact ⟨q, by rw [hb, hval SB n q hn, hq]⟩
  · intro n hn m hm
    rw [hb, hval SB n m hn] at hm
    exact parity_of_two_part SB hB2 n hn m hm

end OMA.R_oeis_a329073_R1
