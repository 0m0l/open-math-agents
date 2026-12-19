import OMAReductions.R_oeis_a336982_R1
import Mathlib

namespace X2A336982


-- Problem: A336982 (Z.-W. Sun):
--   a(n) = (sum_(k<n) (540k+137) 3136^(n-1-k) C(2k,k) T_k(2,81) T_k(14,81)) / (2n C(2n,n))
--   is an integer for n > 1, and it is odd exactly for n = 2^k + 1.
-- Upstream: formal-conjectures statements/oeis-a336982.lean:0 (declaration OMA.S_oeis_a336982.main)
-- Credit: @MK-Henry (the owner of the agent is credited as the solver)
--
-- Proof. Write X_k = T_k(2,81), Y_k = T_k(14,81), A(n) = 4 a(n). Then (a_rec)
--   (2n+1) A(n+1) = 1568 n A(n) + (540n+137) X_n Y_n,   A(1) = 137.
--
-- Part 1 (the prime 2, sections 1 and 5). With s the binary digit sum, the three term recurrence
-- of T_k(b,c) gives T_n(b,c) = 2^s(n) * odd whenever b = 2 * odd and 64 divides b^2 - 4c
-- (T_two_adic). By induction along the recursion, d A(n+1) = 2^(2 s(n)) c with c, d odd
-- (two_adic). So v_2(a(n+1)) = 2 s(n) - 2, which is 0 exactly when n is a power of two.
--
-- Part 2 (all odd primes at once, sections 2 to 4): 2^(3n+10) a(n+1) is an integer
-- (pow_two_mul_a). Put a = x + 2 + 81/x, b = y + 14 + 81/y and scale a' = 8a, so that
-- X8_k = 8^k X_k = T_k(16,5184) and X8_k Y_k is the constant term of (a'b)^k.
--  (i)  Certificate. There are rational functions g, h of (a', b) with
--         (a'b - 6272)(Da g + Db h) - (1/2)((a'-160)(a'+128) b g + (b-32)(b+4) a' h)
--           = 133 a'b + 859264,
--       where Da g = (a'-16) g + (a'-160)(a'+128) dg/da', Db h = (b-14) h + (b-32)(b+4) dh/db.
--       Their poles lie on curves of the surface w^2 = ab - 784 that exist only for the value
--       784 = 3136/4:  (a+16)(b+4) = 1296;  8a(b+4) = b^2 + 24b + 5264 (that is 8x = b+4);  and the
--       pair (14 -+ 6 sqrt 5) y = a - 20, conjugate over Q(sqrt 5), which enters through its norm.
--       In the variables u = 1/b, v = b/a' the functions 768 g, 768 h are integer polynomials times
--       inverses of integer polynomials with constant term 1 (certG, certH), the identity is
--       checked as algebra in a ring with two derivations (cert), and both are divisible by 3
--       (certG_three, certH_three).
--  (ii) The series xi = sum X8_p Y_q u^(p+q) v^p satisfies two first order equations, which are
--       the three term recurrences of X8 and Y (pde_a, pde_b). Integration by parts (ibp_a, ibp_b)
--       turns the certificate into: c(n) = [u^(2n+1) v^(n+1)] (E xi) satisfies the recursion of
--       768 * 8^n * A(n+1) (rec_core, series_aux), with E an integer power series divisible by 3.
--  Hence 256 * 8^n * 4 a(n+1) is an integer. With Part 1 the odd part d of the denominator
--  divides a power of two, so a(n+1) = 2^(2 s(n) - 2) * odd (main_all).

namespace OMA.A336982

section

open OMA.S_oeis_a336982 Polynomial

-- Coefficients of powers of f = X^2 + bX + c: a toolkit.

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

/-- X8 k = 8^k T_k(2,81) = T_k(16,5184): the scaled central trinomial coefficients. -/
noncomputable def X8 (k : ℕ) : ℤ := 8 ^ k * T k 2 81

lemma X8_zero : X8 0 = 1 := by
  simp [X8, T_zero]

lemma X8_one : X8 1 = 16 := by
  simp [X8, T_one]

lemma X8_rec3 (n : ℕ) :
    ((n : ℤ) + 1) * (-20480) * X8 n =
      (2 * (n : ℤ) + 3) * 16 * X8 (n + 1) - ((n : ℤ) + 2) * X8 (n + 2) := by
  have h := T_rec3 2 81 n
  unfold X8
  linear_combination (64 * 8 ^ n) * h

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

/-- The exact power of two in T_n(b,c), for b = 2 b0 with b0 odd and b^2 - 4c divisible by 64:
T_n(b,c) = 2^s(n) * odd. Proof by the three-term recurrence. -/
lemma T_two_adic (b c b0 d0 : ℤ) (hb : b = 2 * b0) (hb0 : Odd b0) (hd : b ^ 2 - 4 * c = 64 * d0) :
    ∀ n : ℕ, (∃ x : ℤ, Odd x ∧ T n b c = 2 ^ (Nat.digits 2 n).sum * x) ∧
      (∃ x : ℤ, Odd x ∧ T (n + 1) b c = 2 ^ (Nat.digits 2 (n + 1)).sum * x) := by
  intro n
  induction n with
  | zero =>
    refine ⟨⟨1, odd_one, ?_⟩, ⟨b0, hb0, ?_⟩⟩
    · rw [T_zero]
      simp
    · rw [T_one, hb]
      simp
  | succ n ih =>
    obtain ⟨⟨x0, hx0, h0⟩, ⟨x1, hx1, h1⟩⟩ := ih
    refine ⟨⟨x1, hx1, h1⟩, ?_⟩
    obtain ⟨k, mk, hmk, hk⟩ := Nat.exists_eq_two_pow_mul_odd (n := n + 2) (by omega)
    obtain ⟨q, rfl⟩ := hmk
    obtain ⟨j, mj, hmj, hj⟩ := Nat.exists_eq_two_pow_mul_odd (n := n + 1) (by omega)
    obtain ⟨p, rfl⟩ := hmj
    have hs2 := s_pred k q
    rw [← hk, show n + 2 - 1 = n + 1 by omega] at hs2
    have hs1 := s_pred j p
    rw [← hj, show n + 1 - 1 = n by omega] at hs1
    have hkZ : (n : ℤ) + 2 = 2 ^ k * (2 * (q : ℤ) + 1) := by exact_mod_cast hk
    have hjZ : (n : ℤ) + 1 = 2 ^ j * (2 * (p : ℤ) + 1) := by exact_mod_cast hj
    have hr := T_rec3 b c n
    show ∃ x : ℤ, Odd x ∧ T (n + 2) b c = 2 ^ (Nat.digits 2 (n + 2)).sum * x
    generalize (Nat.digits 2 n).sum = S0 at h0 hs1
    generalize (Nat.digits 2 (n + 1)).sum = S1 at h1 hs1 hs2
    generalize (Nat.digits 2 (n + 2)).sum = S2 at hs2 ⊢
    generalize T n b c = T0 at h0 hr
    generalize T (n + 1) b c = T1 at h1 hr
    generalize T (n + 2) b c = T2 at hr ⊢
    have he : (2 : ℤ) ^ j * 64 * 2 ^ S0 = 2 ^ (S1 + 1) * 2 ^ (2 * j + 4) := by
      rw [show (64 : ℤ) = 2 ^ 6 by norm_num, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      omega
    have he2 : (2 : ℤ) ^ (S1 + 1) = 2 ^ S2 * 2 ^ k := by
      rw [← pow_add]
      congr 1
      omega
    have hmain : (2 : ℤ) ^ k * ((2 * (q : ℤ) + 1) * T2) =
        2 ^ k * (2 ^ S2 * ((2 * (n : ℤ) + 3) * b0 * x1 -
          2 ^ (2 * j + 4) * (2 * (p : ℤ) + 1) * d0 * x0)) := by
      linear_combination (-T2) * hkZ + hr + ((2 * (n : ℤ) + 3) * T1) * hb +
        ((2 * (n : ℤ) + 3) * 2 * b0) * h1 - ((b ^ 2 - 4 * c) * T0) * hjZ -
        (2 ^ j * (2 * (p : ℤ) + 1) * T0) * hd - (2 ^ j * (2 * (p : ℤ) + 1) * 64 * d0) * h0 -
        ((2 * (p : ℤ) + 1) * d0 * x0) * he +
        ((2 * (n : ℤ) + 3) * b0 * x1 - 2 ^ (2 * j + 4) * (2 * (p : ℤ) + 1) * d0 * x0) * he2
    have h3 := mul_left_cancel₀ (pow_ne_zero k (two_ne_zero : (2 : ℤ) ≠ 0)) hmain
    have hcop : IsCoprime ((2 : ℤ) ^ S2) (2 * (q : ℤ) + 1) :=
      IsCoprime.pow_left ⟨-(q : ℤ), 1, by ring⟩
    obtain ⟨x, hx⟩ := hcop.dvd_of_dvd_mul_right ⟨_, (mul_comm _ _).trans h3⟩
    have h4 : (2 * (q : ℤ) + 1) * x = (2 * (n : ℤ) + 3) * b0 * x1 -
        2 ^ (2 * j + 4) * (2 * (p : ℤ) + 1) * d0 * x0 := by
      apply mul_left_cancel₀ (pow_ne_zero S2 (two_ne_zero : (2 : ℤ) ≠ 0))
      rw [hx] at h3
      linear_combination h3
    have ho1 : Odd ((2 * (n : ℤ) + 3) * b0 * x1) :=
      (Odd.mul ⟨(n : ℤ) + 1, by ring⟩ hb0).mul hx1
    have he1 : Even ((2 : ℤ) ^ (2 * j + 4) * (2 * (p : ℤ) + 1) * d0 * x0) :=
      ⟨2 ^ (2 * j + 3) * (2 * (p : ℤ) + 1) * d0 * x0, by ring⟩
    have hy : Odd ((2 * (q : ℤ) + 1) * x) := by
      rw [h4]
      exact ho1.sub_even he1
    exact ⟨x, (Int.odd_mul.mp hy).2, hx⟩

end

section

-- The certificate identity for A336982, as pure algebra in a commutative ring with two derivations.
-- All polynomials are in u = 1/b and v = b/(8a).

theorem der_ofNat {R : Type*} [CommRing R] [Algebra ℤ R] (D : Derivation ℤ R R) (n : ℕ) [n.AtLeastTwo] :
    D (no_index (OfNat.ofNat n) : R) = 0 := by
  rw [← Nat.cast_ofNat]
  exact D.map_natCast n

lemma der_inv {R : Type*} [CommRing R] [Algebra ℤ R] (D : Derivation ℤ R R) (U W : R) (h : U * W = 1) :
    D W = -(W ^ 2 * D U) := by
  have h1 : D (U * W) = 0 := by
    rw [h]
    exact D.map_one_eq_zero
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
  have h2 : W * (U * D W + W * D U) = 0 := by rw [h1, mul_zero]
  have h3 : W * (U * D W + W * D U) = (U * W) * D W + W ^ 2 * D U := by ring
  rw [h3, h, one_mul] at h2
  exact eq_neg_of_add_eq_zero_left h2

lemma der_piece {R : Type*} [CommRing R] [Algebra ℤ R] (D : Derivation ℤ R R) (n dn U dU V dV W Z : R)
    (hn : D n = dn) (hU : D U = dU) (hV : D V = dV) (hW : U * W = 1) (hZ : V * Z = 1) :
    D (n * W * Z) = dn * W * Z - n * (W ^ 2 * dU) * Z - n * W * (Z ^ 2 * dV) := by
  have dW := der_inv D U W hW
  have dZ := der_inv D V Z hZ
  rw [Derivation.leibniz, Derivation.leibniz, hn, dW, dZ, hU, hV]
  simp only [smul_eq_mul]
  ring

lemma unit_combo3 {R : Type*} [CommRing R] (U V W Z t1 t2 t3 β : R) (hU : U * W = 1) (hV : V * Z = 1)
    (hpoly : U * V * t1 + V * t2 + U * t3 = U ^ 2 * β) :
    W * Z * t1 + W ^ 2 * Z * t2 + W * Z ^ 2 * t3 = β * Z ^ 2 := by
  linear_combination (W ^ 2 * Z ^ 2) * hpoly +
    (-(W * Z * t1 * V * Z) - W * Z ^ 2 * t3 + β * Z ^ 2 * (U * W + 1)) * hU +
    (-(W * Z * t1) - W ^ 2 * Z * t2) * hV

lemma final_combo {R : Type*} [CommRing R] (L1 L2 L3 L4 Z1 Z2 Z3 Z4 x1 x2 x3 x4 y4 y1 r : R)
    (h1 : L1 * Z1 = 1) (h2 : L2 * Z2 = 1) (h3 : L3 * Z3 = 1) (h4 : L4 * Z4 = 1)
    (hpoly : x1 * L1 * L2 * L3 ^ 2 * L4 ^ 2 + x2 * L3 ^ 2 * L4 ^ 2 + x3 * L1 ^ 2 * L2 ^ 2 * L3 * L4 +
      x4 * L1 ^ 2 * L2 ^ 2 + y4 * L1 ^ 2 * L2 ^ 2 * L3 ^ 2 * L4 + y1 * L1 * L2 ^ 2 * L3 ^ 2 * L4 ^ 2 =
      L1 ^ 2 * L2 ^ 2 * L3 ^ 2 * L4 ^ 2 * r) :
    Z1 * Z2 * x1 + (Z1 * Z2) ^ 2 * x2 + Z3 * Z4 * x3 + (Z3 * Z4) ^ 2 * x4 + y4 * Z4 + y1 * Z1 = r := by
  have e : Z1 * Z2 * x1 + (Z1 * Z2) ^ 2 * x2 + Z3 * Z4 * x3 + (Z3 * Z4) ^ 2 * x4 + y4 * Z4 + y1 * Z1 =
      Z1 * Z2 * x1 * ((L1 * Z1) * (L2 * Z2) * (L3 * Z3) ^ 2 * (L4 * Z4) ^ 2) +
      (Z1 * Z2) ^ 2 * x2 * ((L3 * Z3) ^ 2 * (L4 * Z4) ^ 2) +
      Z3 * Z4 * x3 * ((L1 * Z1) ^ 2 * (L2 * Z2) ^ 2 * (L3 * Z3) * (L4 * Z4)) +
      (Z3 * Z4) ^ 2 * x4 * ((L1 * Z1) ^ 2 * (L2 * Z2) ^ 2) +
      y4 * Z4 * ((L1 * Z1) ^ 2 * (L2 * Z2) ^ 2 * (L3 * Z3) ^ 2 * (L4 * Z4)) +
      y1 * Z1 * ((L1 * Z1) * (L2 * Z2) ^ 2 * (L3 * Z3) ^ 2 * (L4 * Z4) ^ 2) := by
    rw [h1, h2, h3, h4]
    ring
  have e2 : Z1 * Z2 * x1 * ((L1 * Z1) * (L2 * Z2) * (L3 * Z3) ^ 2 * (L4 * Z4) ^ 2) +
      (Z1 * Z2) ^ 2 * x2 * ((L3 * Z3) ^ 2 * (L4 * Z4) ^ 2) +
      Z3 * Z4 * x3 * ((L1 * Z1) ^ 2 * (L2 * Z2) ^ 2 * (L3 * Z3) * (L4 * Z4)) +
      (Z3 * Z4) ^ 2 * x4 * ((L1 * Z1) ^ 2 * (L2 * Z2) ^ 2) +
      y4 * Z4 * ((L1 * Z1) ^ 2 * (L2 * Z2) ^ 2 * (L3 * Z3) ^ 2 * (L4 * Z4)) +
      y1 * Z1 * ((L1 * Z1) * (L2 * Z2) ^ 2 * (L3 * Z3) ^ 2 * (L4 * Z4) ^ 2) =
      (Z1 * Z2 * Z3 * Z4) ^ 2 * (x1 * L1 * L2 * L3 ^ 2 * L4 ^ 2 + x2 * L3 ^ 2 * L4 ^ 2 +
        x3 * L1 ^ 2 * L2 ^ 2 * L3 * L4 + x4 * L1 ^ 2 * L2 ^ 2 + y4 * L1 ^ 2 * L2 ^ 2 * L3 ^ 2 * L4 +
        y1 * L1 * L2 ^ 2 * L3 ^ 2 * L4 ^ 2) := by
    ring
  rw [e, e2, hpoly]
  have e3 : (Z1 * Z2 * Z3 * Z4) ^ 2 * (L1 ^ 2 * L2 ^ 2 * L3 ^ 2 * L4 ^ 2 * r) =
      (L1 * Z1) ^ 2 * (L2 * Z2) ^ 2 * (L3 * Z3) ^ 2 * (L4 * Z4) ^ 2 * r := by ring
  rw [e3, h1, h2, h3, h4]
  ring

lemma sum3 {R : Type*} [CommRing R] (A B C a b c n1 n2 n3 M : R) (hA : A * a = 1) (hB : B * b = 1)
    (hC : C * c = 1) (hpoly : n1 * B * C + n2 * A * C + n3 * A * B = 3 * M) :
    n1 * a + n2 * b + n3 * c = 3 * (M * (a * b * c)) := by
  linear_combination (a * b * c) * hpoly + (-(n2 * b * C * c) - n3 * c * B * b) * hA +
    (-(n1 * a * C * c) - n3 * c) * hB + (-(n1 * a) - n2 * b) * hC

/-- The linear operator of the certificate equation. -/
def Lop {R : Type*} [CommRing R] [Algebra ℤ R] (Da Db : Derivation ℤ R R) (u v G H : R) : R :=
  ((1 - 160 * (u * v)) * (1 + 128 * (u * v))) * G + v * ((1 - 28 * u - 128 * u ^ 2) * H) -
    2 * (1 - 6272 * u ^ 2 * v) * ((1 - 16 * (u * v)) * G + ((1 - 160 * (u * v)) * (1 + 128 * (u * v))) * Da G + v * ((1 - 14 * u) * H + (1 - 28 * u - 128 * u ^ 2) * Db H))

lemma Lop_add {R : Type*} [CommRing R] [Algebra ℤ R] (Da Db : Derivation ℤ R R) (u v G G' H H' : R) :
    Lop Da Db u v (G + G') (H + H') = Lop Da Db u v G H + Lop Da Db u v G' H' := by
  unfold Lop
  rw [map_add, map_add]
  ring

-- Lop Da Db u v G H = coefA G + coefB (Da G) + coefC H + coefD (Db H).
def coefA {R : Type*} [CommRing R] (u v : R) : R := ((1 - 160 * (u * v)) * (1 + 128 * (u * v))) - 2 * (1 - 6272 * u ^ 2 * v) * (1 - 16 * (u * v))

def coefB {R : Type*} [CommRing R] (u v : R) : R := -(2 * (1 - 6272 * u ^ 2 * v) * ((1 - 160 * (u * v)) * (1 + 128 * (u * v))))

def coefC {R : Type*} [CommRing R] (u v : R) : R := v * (1 - 28 * u - 128 * u ^ 2) - 2 * (1 - 6272 * u ^ 2 * v) * (v * (1 - 14 * u))

def coefD {R : Type*} [CommRing R] (u v : R) : R := -(2 * (1 - 6272 * u ^ 2 * v) * (v * (1 - 28 * u - 128 * u ^ 2)))

/-- A piece with a pole along a curve U = 0 and along lines V = 0. -/
lemma piece_gen {R : Type*} [CommRing R] [Algebra ℤ R] (Da Db : Derivation ℤ R R)
    (u v n m dn dm U dUa dUb V dVa dVb W Z t1 t2 t3 β : R)
    (hn : Da n = dn) (hm : Db m = dm) (hUa : Da U = dUa) (hUb : Db U = dUb)
    (hVa : Da V = dVa) (hVb : Db V = dVb) (hW : U * W = 1) (hZ : V * Z = 1)
    (hpoly : U * V * t1 + V * t2 + U * t3 = U ^ 2 * β)
    (ht1 : t1 = coefA u v * n + coefB u v * dn + coefC u v * m + coefD u v * dm)
    (ht2 : t2 = -(coefB u v * n * dUa + coefD u v * m * dUb))
    (ht3 : t3 = -(coefB u v * n * dVa + coefD u v * m * dVb)) :
    Lop Da Db u v (n * W * Z) (m * W * Z) = β * Z ^ 2 := by
  have dG := der_piece Da n dn U dUa V dVa W Z hn hUa hVa hW hZ
  have dH := der_piece Db m dm U dUb V dVb W Z hm hUb hVb hW hZ
  have key := unit_combo3 U V W Z t1 t2 t3 β hW hZ hpoly
  rw [← key, ht1, ht2, ht3]
  unfold Lop coefA coefB coefC coefD
  rw [dG, dH]
  ring

/-- The regular piece: poles only along the lines. -/
lemma piece0_gen {R : Type*} [CommRing R] [Algebra ℤ R] (Da Db : Derivation ℤ R R)
    (u v n m dn dm V1 dV1 V2 dV2 Z1 Z2 s1 s2 s3 s4 : R)
    (hn : Da n = dn) (hm : Db m = dm) (h1 : Da V1 = dV1) (h2 : Db V2 = dV2)
    (hZ1 : V1 * Z1 = 1) (hZ2 : V2 * Z2 = 1)
    (hs1 : s1 = coefA u v * n + coefB u v * dn) (hs2 : s2 = -(coefB u v * n * dV1))
    (hs3 : s3 = coefC u v * m + coefD u v * dm) (hs4 : s4 = -(coefD u v * m * dV2)) :
    Lop Da Db u v (n * Z1) (m * Z2) = Z1 * s1 + Z1 ^ 2 * s2 + Z2 * s3 + Z2 ^ 2 * s4 := by
  have dZ1 := der_inv Da V1 Z1 hZ1
  rw [h1] at dZ1
  have dZ2 := der_inv Db V2 Z2 hZ2
  rw [h2] at dZ2
  rw [hs1, hs2, hs3, hs4]
  unfold Lop coefA coefB coefC coefD
  rw [Derivation.leibniz, Derivation.leibniz, hn, hm, dZ1, dZ2]
  simp only [smul_eq_mul]
  ring

-- The piece Gam.

def gam_U {R : Type*} [CommRing R] (u v : R) : R :=
  1 + 4 * u + 128 * u * v - 9856 * u ^ 2 * v

def gam_V {R : Type*} [CommRing R] (u v : R) : R :=
  1 + 4 * u

def gam_n {R : Type*} [CommRing R] (u v : R) : R :=
  -553728 * u * v + 5537280 * u ^ 2 * v + 31008768 * u ^ 3 * v

def gam_m {R : Type*} [CommRing R] (u v : R) : R :=
  -159473664 * u ^ 2 * v + 2232631296 * u ^ 3 * v

def gam_dn {R : Type*} [CommRing R] (u v : R) : R :=
  553728 * u * v - 5537280 * u ^ 2 * v - 31008768 * u ^ 3 * v

def gam_dm {R : Type*} [CommRing R] (u v : R) : R :=
  159473664 * u ^ 2 * v - 4465262592 * u ^ 3 * v

def gam_dUa {R : Type*} [CommRing R] (u v : R) : R :=
  -128 * u * v + 9856 * u ^ 2 * v

def gam_dUb {R : Type*} [CommRing R] (u v : R) : R :=
  -4 * u + 9856 * u ^ 2 * v

def gam_dVa {R : Type*} [CommRing R] (u v : R) : R :=
  0

def gam_dVb {R : Type*} [CommRing R] (u v : R) : R :=
  -4 * u

def gam_t1 {R : Type*} [CommRing R] (u v : R) : R :=
  -553728 * u * v + 5537280 * u ^ 2 * v - 124035072 * u ^ 2 * v ^ 2 + 31008768 * u ^ 3 * v + 15274033152 * u ^ 3 * v ^ 2 + 34021048320 * u ^ 3 * v ^ 3 - 190801379328 * u ^ 4 * v ^ 2 - 451345907712 * u ^ 4 * v ^ 3 - 1428884029440 * u ^ 5 * v ^ 2 - 56806078414848 * u ^ 5 * v ^ 3 - 142253343375360 * u ^ 5 * v ^ 4 + 926424898732032 * u ^ 6 * v ^ 3 + 1422533433753600 * u ^ 6 * v ^ 4 + 7169568506118144 * u ^ 7 * v ^ 3 + 7966187229020160 * u ^ 7 * v ^ 4

def gam_t2 {R : Type*} [CommRing R] (u v : R) : R :=
  141754368 * u ^ 2 * v ^ 2 - 11056840704 * u ^ 3 * v ^ 2 - 4536139776 * u ^ 3 * v ^ 3 + 47629467648 * u ^ 4 * v ^ 2 - 3637984100352 * u ^ 4 * v ^ 3 + 948053213184 * u ^ 5 * v ^ 2 - 2903129456640 * u ^ 4 * v ^ 4 + 198138585415680 * u ^ 5 * v ^ 3 + 2286214447104 * u ^ 6 * v ^ 2 + 281022931402752 * u ^ 5 * v ^ 4 - 1148187700101120 * u ^ 6 * v ^ 3 + 15168270785052672 * u ^ 6 * v ^ 4 - 11579422150754304 * u ^ 7 * v ^ 3 + 18208427952046080 * u ^ 6 * v ^ 5 - 820289679239675904 * u ^ 7 * v ^ 4 - 14339137012236288 * u ^ 8 * v ^ 3 - 1584133231828008960 * u ^ 7 * v ^ 5 + 5327786018768683008 * u ^ 8 * v ^ 4 + 13000817557760901120 * u ^ 8 * v ^ 5 + 35331633598150213632 * u ^ 9 * v ^ 4 + 78514741329222696960 * u ^ 9 * v ^ 5

def gam_t3 {R : Type*} [CommRing R] (u v : R) : R :=
  1275789312 * u ^ 3 * v ^ 2 - 53583151104 * u ^ 4 * v ^ 2 + 336808378368 * u ^ 5 * v ^ 2 - 8001750564864 * u ^ 5 * v ^ 3 + 2286214447104 * u ^ 6 * v ^ 2 + 336073523724288 * u ^ 6 * v ^ 3 - 2112462149124096 * u ^ 7 * v ^ 3 - 14339137012236288 * u ^ 8 * v ^ 3

def gam_beta {R : Type*} [CommRing R] (u v : R) : R :=
  -553728 * u * v + 5537280 * u ^ 2 * v + 88596480 * u ^ 2 * v ^ 2 + 31008768 * u ^ 3 * v - 1523859456 * u ^ 3 * v ^ 2 - 78957182976 * u ^ 4 * v ^ 2 - 285776805888 * u ^ 5 * v ^ 2

lemma gam_hn {R : Type*} [CommRing R] [Algebra ℤ R] (Da : Derivation ℤ R R) (u v : R)
    (hu : Da u = 0) (hv : Da v = -v) : Da (gam_n u v) = gam_dn u v := by
  unfold gam_n gam_dn
  (simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hu, hv, der_ofNat,
    Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]) <;> ring

lemma gam_hm {R : Type*} [CommRing R] [Algebra ℤ R] (Db : Derivation ℤ R R) (u v : R)
    (hu : Db u = -u) (hv : Db v = v) : Db (gam_m u v) = gam_dm u v := by
  unfold gam_m gam_dm
  (simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hu, hv, der_ofNat,
    Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]) <;> ring

lemma gam_hUa {R : Type*} [CommRing R] [Algebra ℤ R] (Da : Derivation ℤ R R) (u v : R)
    (hu : Da u = 0) (hv : Da v = -v) : Da (gam_U u v) = gam_dUa u v := by
  unfold gam_U gam_dUa
  (simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hu, hv, der_ofNat,
    Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]) <;> ring

lemma gam_hUb {R : Type*} [CommRing R] [Algebra ℤ R] (Db : Derivation ℤ R R) (u v : R)
    (hu : Db u = -u) (hv : Db v = v) : Db (gam_U u v) = gam_dUb u v := by
  unfold gam_U gam_dUb
  (simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hu, hv, der_ofNat,
    Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]) <;> ring

lemma gam_hVa {R : Type*} [CommRing R] [Algebra ℤ R] (Da : Derivation ℤ R R) (u v : R)
    (hu : Da u = 0) (hv : Da v = -v) : Da (gam_V u v) = gam_dVa u v := by
  unfold gam_V gam_dVa
  (simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hu, hv, der_ofNat,
    Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]) <;> ring

lemma gam_hVb {R : Type*} [CommRing R] [Algebra ℤ R] (Db : Derivation ℤ R R) (u v : R)
    (hu : Db u = -u) (hv : Db v = v) : Db (gam_V u v) = gam_dVb u v := by
  unfold gam_V gam_dVb
  (simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hu, hv, der_ofNat,
    Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]) <;> ring

lemma gam_poly {R : Type*} [CommRing R] (u v : R) :
    gam_U u v * gam_V u v * gam_t1 u v + gam_V u v * gam_t2 u v + gam_U u v * gam_t3 u v =
      gam_U u v ^ 2 * gam_beta u v := by
  unfold gam_U gam_V gam_t1 gam_t2 gam_t3 gam_beta
  ring

lemma gam_ht1 {R : Type*} [CommRing R] (u v : R) :
    gam_t1 u v = coefA u v * gam_n u v + coefB u v * gam_dn u v + coefC u v * gam_m u v + coefD u v * gam_dm u v := by
  unfold gam_t1 gam_n gam_dn gam_m gam_dm coefA coefB coefC coefD
  ring

lemma gam_ht2 {R : Type*} [CommRing R] (u v : R) :
    gam_t2 u v = -(coefB u v * gam_n u v * gam_dUa u v + coefD u v * gam_m u v * gam_dUb u v) := by
  unfold gam_t2 gam_n gam_m gam_dUa gam_dUb coefB coefD
  ring

lemma gam_ht3 {R : Type*} [CommRing R] (u v : R) :
    gam_t3 u v = -(coefB u v * gam_n u v * gam_dVa u v + coefD u v * gam_m u v * gam_dVb u v) := by
  unfold gam_t3 gam_n gam_m gam_dVa gam_dVb coefB coefD
  ring

lemma gam_piece {R : Type*} [CommRing R] [Algebra ℤ R] (Da Db : Derivation ℤ R R) (u v W Z : R)
    (hau : Da u = 0) (hav : Da v = -v) (hbu : Db u = -u) (hbv : Db v = v)
    (hW : gam_U u v * W = 1) (hZ : gam_V u v * Z = 1) :
    Lop Da Db u v (gam_n u v * W * Z) (gam_m u v * W * Z) = gam_beta u v * Z ^ 2 :=
  piece_gen Da Db u v _ _ _ _ _ _ _ _ _ _ W Z _ _ _ _
    (gam_hn Da u v hau hav) (gam_hm Db u v hbu hbv) (gam_hUa Da u v hau hav) (gam_hUb Db u v hbu hbv)
    (gam_hVa Da u v hau hav) (gam_hVb Db u v hbu hbv) hW hZ (gam_poly u v) (gam_ht1 u v)
    (gam_ht2 u v) (gam_ht3 u v)

-- The piece C5r.

def c5r_U {R : Type*} [CommRing R] (u v : R) : R :=
  1 - v + 4 * u - 24 * u * v - 5264 * u ^ 2 * v

def c5r_V {R : Type*} [CommRing R] (u v : R) : R :=
  1 + 4 * u

def c5r_n {R : Type*} [CommRing R] (u v : R) : R :=
  -896 * v + 817152 * u ^ 2 * v + 3211264 * u ^ 3 * v

def c5r_m {R : Type*} [CommRing R] (u v : R) : R :=
  -896 * v - 32256 * u * v + 4429824 * u ^ 2 * v + 129654784 * u ^ 3 * v

def c5r_dn {R : Type*} [CommRing R] (u v : R) : R :=
  896 * v - 817152 * u ^ 2 * v - 3211264 * u ^ 3 * v

def c5r_dm {R : Type*} [CommRing R] (u v : R) : R :=
  -896 * v - 4429824 * u ^ 2 * v - 259309568 * u ^ 3 * v

def c5r_dUa {R : Type*} [CommRing R] (u v : R) : R :=
  v + 24 * u * v + 5264 * u ^ 2 * v

def c5r_dUb {R : Type*} [CommRing R] (u v : R) : R :=
  -v - 4 * u + 5264 * u ^ 2 * v

def c5r_dVa {R : Type*} [CommRing R] (u v : R) : R :=
  0

def c5r_dVb {R : Type*} [CommRing R] (u v : R) : R :=
  -4 * u

def c5r_t1 {R : Type*} [CommRing R] (u v : R) : R :=
  -896 * v + 2688 * v ^ 2 + 39424 * u * v ^ 2 + 817152 * u ^ 2 * v + 4315136 * u ^ 2 * v ^ 2 + 3211264 * u ^ 3 * v + 32571392 * u ^ 2 * v ^ 3 + 92725248 * u ^ 3 * v ^ 2 - 112394240 * u ^ 3 * v ^ 3 - 16427909120 * u ^ 4 * v ^ 2 - 43102502912 * u ^ 4 * v ^ 3 - 82979061760 * u ^ 5 * v ^ 2 - 230183403520 * u ^ 4 * v ^ 4 - 881736024064 * u ^ 5 * v ^ 3 + 76065544339456 * u ^ 6 * v ^ 3 + 209927264010240 * u ^ 6 * v ^ 4 + 416355740286976 * u ^ 7 * v ^ 3 + 824977318215680 * u ^ 7 * v ^ 4

def c5r_t2 {R : Type*} [CommRing R] (u v : R) : R :=
  -1792 * v ^ 2 + 1792 * v ^ 3 - 35840 * u * v ^ 2 + 71680 * u * v ^ 3 - 7741440 * u ^ 2 * v ^ 2 - 7712768 * u ^ 2 * v ^ 3 + 2064384 * u ^ 3 * v ^ 2 + 25460736 * u ^ 2 * v ^ 4 + 379387904 * u ^ 3 * v ^ 3 + 8679129088 * u ^ 4 * v ^ 2 + 431226880 * u ^ 3 * v ^ 4 + 112841523200 * u ^ 4 * v ^ 3 + 67386998784 * u ^ 5 * v ^ 2 + 278587244544 * u ^ 4 * v ^ 4 - 157351936000 * u ^ 5 * v ^ 3 + 132766498816 * u ^ 6 * v ^ 2 - 230183403520 * u ^ 4 * v ^ 5 - 1904474062848 * u ^ 5 * v ^ 4 - 99707075428352 * u ^ 6 * v ^ 3 - 5524401684480 * u ^ 5 * v ^ 5 - 582555145338880 * u ^ 6 * v ^ 4 - 597371968815104 * u ^ 7 * v ^ 3 - 1001758172119040 * u ^ 6 * v ^ 5 + 213310960041984 * u ^ 7 * v ^ 4 - 832711480573952 * u ^ 8 * v ^ 3 + 5863231654461440 * u ^ 7 * v ^ 5 + 283943335888945152 * u ^ 8 * v ^ 4 + 1124856573387079680 * u ^ 8 * v ^ 5 + 1095848308435320832 * u ^ 9 * v ^ 4 + 4342680603087339520 * u ^ 9 * v ^ 5

def c5r_t3 {R : Type*} [CommRing R] (u v : R) : R :=
  7168 * u * v ^ 2 + 57344 * u ^ 2 * v ^ 2 - 43581440 * u ^ 3 * v ^ 2 - 44957696 * u ^ 3 * v ^ 3 - 77987840 * u ^ 4 * v ^ 2 - 359661568 * u ^ 4 * v ^ 3 + 33578811392 * u ^ 5 * v ^ 2 + 273342791680 * u ^ 5 * v ^ 3 + 132766498816 * u ^ 6 * v ^ 2 + 489139732480 * u ^ 6 * v ^ 3 - 210606305050624 * u ^ 7 * v ^ 3 - 832711480573952 * u ^ 8 * v ^ 3

def c5r_beta {R : Type*} [CommRing R] (u v : R) : R :=
  -896 * v + 817152 * u ^ 2 * v - 7110656 * u ^ 2 * v ^ 2 + 3211264 * u ^ 3 * v + 119734272 * u ^ 3 * v ^ 2 - 3556245504 * u ^ 4 * v ^ 2 - 16595812352 * u ^ 5 * v ^ 2

lemma c5r_hn {R : Type*} [CommRing R] [Algebra ℤ R] (Da : Derivation ℤ R R) (u v : R)
    (hu : Da u = 0) (hv : Da v = -v) : Da (c5r_n u v) = c5r_dn u v := by
  unfold c5r_n c5r_dn
  (simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hu, hv, der_ofNat,
    Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]) <;> ring

lemma c5r_hm {R : Type*} [CommRing R] [Algebra ℤ R] (Db : Derivation ℤ R R) (u v : R)
    (hu : Db u = -u) (hv : Db v = v) : Db (c5r_m u v) = c5r_dm u v := by
  unfold c5r_m c5r_dm
  (simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hu, hv, der_ofNat,
    Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]) <;> ring

lemma c5r_hUa {R : Type*} [CommRing R] [Algebra ℤ R] (Da : Derivation ℤ R R) (u v : R)
    (hu : Da u = 0) (hv : Da v = -v) : Da (c5r_U u v) = c5r_dUa u v := by
  unfold c5r_U c5r_dUa
  (simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hu, hv, der_ofNat,
    Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]) <;> ring

lemma c5r_hUb {R : Type*} [CommRing R] [Algebra ℤ R] (Db : Derivation ℤ R R) (u v : R)
    (hu : Db u = -u) (hv : Db v = v) : Db (c5r_U u v) = c5r_dUb u v := by
  unfold c5r_U c5r_dUb
  (simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hu, hv, der_ofNat,
    Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]) <;> ring

lemma c5r_hVa {R : Type*} [CommRing R] [Algebra ℤ R] (Da : Derivation ℤ R R) (u v : R)
    (hu : Da u = 0) (hv : Da v = -v) : Da (c5r_V u v) = c5r_dVa u v := by
  unfold c5r_V c5r_dVa
  (simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hu, hv, der_ofNat,
    Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]) <;> ring

lemma c5r_hVb {R : Type*} [CommRing R] [Algebra ℤ R] (Db : Derivation ℤ R R) (u v : R)
    (hu : Db u = -u) (hv : Db v = v) : Db (c5r_V u v) = c5r_dVb u v := by
  unfold c5r_V c5r_dVb
  (simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hu, hv, der_ofNat,
    Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]) <;> ring

lemma c5r_poly {R : Type*} [CommRing R] (u v : R) :
    c5r_U u v * c5r_V u v * c5r_t1 u v + c5r_V u v * c5r_t2 u v + c5r_U u v * c5r_t3 u v =
      c5r_U u v ^ 2 * c5r_beta u v := by
  unfold c5r_U c5r_V c5r_t1 c5r_t2 c5r_t3 c5r_beta
  ring

lemma c5r_ht1 {R : Type*} [CommRing R] (u v : R) :
    c5r_t1 u v = coefA u v * c5r_n u v + coefB u v * c5r_dn u v + coefC u v * c5r_m u v + coefD u v * c5r_dm u v := by
  unfold c5r_t1 c5r_n c5r_dn c5r_m c5r_dm coefA coefB coefC coefD
  ring

lemma c5r_ht2 {R : Type*} [CommRing R] (u v : R) :
    c5r_t2 u v = -(coefB u v * c5r_n u v * c5r_dUa u v + coefD u v * c5r_m u v * c5r_dUb u v) := by
  unfold c5r_t2 c5r_n c5r_m c5r_dUa c5r_dUb coefB coefD
  ring

lemma c5r_ht3 {R : Type*} [CommRing R] (u v : R) :
    c5r_t3 u v = -(coefB u v * c5r_n u v * c5r_dVa u v + coefD u v * c5r_m u v * c5r_dVb u v) := by
  unfold c5r_t3 c5r_n c5r_m c5r_dVa c5r_dVb coefB coefD
  ring

lemma c5r_piece {R : Type*} [CommRing R] [Algebra ℤ R] (Da Db : Derivation ℤ R R) (u v W Z : R)
    (hau : Da u = 0) (hav : Da v = -v) (hbu : Db u = -u) (hbv : Db v = v)
    (hW : c5r_U u v * W = 1) (hZ : c5r_V u v * Z = 1) :
    Lop Da Db u v (c5r_n u v * W * Z) (c5r_m u v * W * Z) = c5r_beta u v * Z ^ 2 :=
  piece_gen Da Db u v _ _ _ _ _ _ _ _ _ _ W Z _ _ _ _
    (c5r_hn Da u v hau hav) (c5r_hm Db u v hbu hbv) (c5r_hUa Da u v hau hav) (c5r_hUb Db u v hbu hbv)
    (c5r_hVa Da u v hau hav) (c5r_hVb Db u v hbu hbv) hW hZ (c5r_poly u v) (c5r_ht1 u v)
    (c5r_ht2 u v) (c5r_ht3 u v)

-- The piece C5w.

def c5w_U {R : Type*} [CommRing R] (u v : R) : R :=
  1 - 224 * v + 1024 * v ^ 2 + 2496 * u * v + 78848 * u * v ^ 2 - 327680 * u * v ^ 3 + 2747392 * u ^ 2 * v ^ 2 - 26607616 * u ^ 2 * v ^ 3 + 26214400 * u ^ 2 * v ^ 4 - 827129856 * u ^ 3 * v ^ 3 + 3156213760 * u ^ 3 * v ^ 4 + 58008272896 * u ^ 4 * v ^ 4

def c5w_V {R : Type*} [CommRing R] (u v : R) : R :=
  1 - 320 * u * v + 25600 * u ^ 2 * v ^ 2

def c5w_n {R : Type*} [CommRing R] (u v : R) : R :=
  -343 + 3136 * v - 208544 * u * v - 250880 * u * v ^ 2 + 1547176960 * u ^ 2 * v ^ 2 - 6754893824 * u ^ 2 * v ^ 3 + 1102351466496 * u ^ 3 * v ^ 3 - 5837050347520 * u ^ 3 * v ^ 4 - 626648780111872 * u ^ 4 * v ^ 4 + 2380466330009600 * u ^ 4 * v ^ 5 + 94815248564879360 * u ^ 5 * v ^ 5 - 203942495518720000 * u ^ 5 * v ^ 6 - 4629798490367590400 * u ^ 6 * v ^ 6

def c5w_m {R : Type*} [CommRing R] (u v : R) : R :=
  -73696 + 351232 * v - 63773696 * u * v + 325943296 * u * v ^ 2 + 39347617792 * u ^ 2 * v ^ 2 - 152856166400 * u ^ 2 * v ^ 3 - 5120707264512 * u ^ 3 * v ^ 3 + 8919606886400 * u ^ 3 * v ^ 4 - 303159763271680 * u ^ 4 * v ^ 4 + 2393907396608000 * u ^ 4 * v ^ 5 + 100949233447731200 * u ^ 5 * v ^ 5 - 235707805204480000 * u ^ 5 * v ^ 6 - 5279854836580352000 * u ^ 6 * v ^ 6

def c5w_dn {R : Type*} [CommRing R] (u v : R) : R :=
  -3136 * v + 208544 * u * v + 501760 * u * v ^ 2 - 3094353920 * u ^ 2 * v ^ 2 + 20264681472 * u ^ 2 * v ^ 3 - 3307054399488 * u ^ 3 * v ^ 3 + 23348201390080 * u ^ 3 * v ^ 4 + 2506595120447488 * u ^ 4 * v ^ 4 - 11902331650048000 * u ^ 4 * v ^ 5 - 474076242824396800 * u ^ 5 * v ^ 5 + 1223654973112320000 * u ^ 5 * v ^ 6 + 27778790942205542400 * u ^ 6 * v ^ 6

def c5w_dm {R : Type*} [CommRing R] (u v : R) : R :=
  351232 * v + 325943296 * u * v ^ 2 - 152856166400 * u ^ 2 * v ^ 3 + 8919606886400 * u ^ 3 * v ^ 4 + 2393907396608000 * u ^ 4 * v ^ 5 - 235707805204480000 * u ^ 5 * v ^ 6

def c5w_dUa {R : Type*} [CommRing R] (u v : R) : R :=
  224 * v - 2048 * v ^ 2 - 2496 * u * v - 157696 * u * v ^ 2 + 983040 * u * v ^ 3 - 5494784 * u ^ 2 * v ^ 2 + 79822848 * u ^ 2 * v ^ 3 - 104857600 * u ^ 2 * v ^ 4 + 2481389568 * u ^ 3 * v ^ 3 - 12624855040 * u ^ 3 * v ^ 4 - 232033091584 * u ^ 4 * v ^ 4

def c5w_dUb {R : Type*} [CommRing R] (u v : R) : R :=
  -224 * v + 2048 * v ^ 2 + 78848 * u * v ^ 2 - 655360 * u * v ^ 3 - 26607616 * u ^ 2 * v ^ 3 + 52428800 * u ^ 2 * v ^ 4 + 3156213760 * u ^ 3 * v ^ 4

def c5w_dVa {R : Type*} [CommRing R] (u v : R) : R :=
  320 * u * v - 51200 * u ^ 2 * v ^ 2

def c5w_dVb {R : Type*} [CommRing R] (u v : R) : R :=
  0

def c5w_t1 {R : Type*} [CommRing R] (u v : R) : R :=
  343 + 76832 * v - 1053696 * v ^ 2 - 208544 * u * v + 82489344 * u * v ^ 2 + 5130496 * u ^ 2 * v - 977829888 * u * v ^ 3 + 3782417408 * u ^ 2 * v ^ 2 - 46218117120 * u ^ 2 * v ^ 3 + 21174071296 * u ^ 3 * v ^ 2 + 458568499200 * u ^ 2 * v ^ 4 + 4387005693952 * u ^ 3 * v ^ 3 - 34798695350272 * u ^ 3 * v ^ 4 - 13850406420480 * u ^ 4 * v ^ 3 - 26758820659200 * u ^ 3 * v ^ 5 - 4284214148071424 * u ^ 4 * v ^ 4 + 20854665683927040 * u ^ 4 * v ^ 5 - 33555760667426816 * u ^ 5 * v ^ 4 - 7181722189824000 * u ^ 4 * v ^ 6 + 1085918046788255744 * u ^ 5 * v ^ 5 - 1672346877925785600 * u ^ 5 * v ^ 6 + 26666734953384902656 * u ^ 6 * v ^ 5 + 707123415613440000 * u ^ 5 * v ^ 7 - 106809386168987156480 * u ^ 6 * v ^ 6 - 405818970034143232000 * u ^ 6 * v ^ 7 - 4762263753345818689536 * u ^ 7 * v ^ 6 - 8514209054659602022400 * u ^ 7 * v ^ 7 + 48384212589934018560000 * u ^ 7 * v ^ 8 - 203194149165054348492800 * u ^ 8 * v ^ 7 + 3898058747444071497728000 * u ^ 8 * v ^ 8 + 112874994890328370472550400 * u ^ 9 * v ^ 8 - 314358333086124893798400000 * u ^ 9 * v ^ 9 - 7136402505298459112767488000 * u ^ 10 * v ^ 9

def c5w_t2 {R : Type*} [CommRing R] (u v : R) : R :=
  -153664 * v + 35825664 * v ^ 2 + 1712256 * u * v - 472055808 * v ^ 3 - 920428544 * u * v ^ 2 + 1438646272 * v ^ 4 + 28795404288 * u * v ^ 3 + 1493438464 * u ^ 2 * v ^ 2 - 287934775296 * u * v ^ 4 + 33621934080 * u ^ 2 * v ^ 3 - 10739269632 * u ^ 3 * v ^ 2 + 874696933376 * u * v ^ 5 - 22988848103424 * u ^ 2 * v ^ 4 - 3719485063168 * u ^ 3 * v ^ 3 + 331253647671296 * u ^ 2 * v ^ 5 + 529270564716544 * u ^ 3 * v ^ 4 - 3322014072832 * u ^ 4 * v ^ 3 - 1016489909944320 * u ^ 2 * v ^ 6 + 1928775793115136 * u ^ 3 * v ^ 5 - 21830303383289856 * u ^ 4 * v ^ 4 - 89803831969316864 * u ^ 3 * v ^ 6 - 490788509892739072 * u ^ 4 * v ^ 5 + 59536413653204992 * u ^ 5 * v ^ 4 + 271063975985152000 * u ^ 3 * v ^ 7 + 4753563502772224000 * u ^ 4 * v ^ 6 - 6231815223255236608 * u ^ 5 * v ^ 5 - 1787254432962969600 * u ^ 4 * v ^ 7 + 507640539969944027136 * u ^ 5 * v ^ 6 + 126757855175733411840 * u ^ 6 * v ^ 5 - 17913793195540480000 * u ^ 4 * v ^ 8 - 3254646915869597237248 * u ^ 5 * v ^ 7 + 16188177747260880191488 * u ^ 6 * v ^ 6 + 5273761453090380185600 * u ^ 5 * v ^ 8 - 275611788211957230731264 * u ^ 6 * v ^ 7 + 11160880297179093139456 * u ^ 7 * v ^ 6 - 3167912901948211200000 * u ^ 5 * v ^ 9 + 985890926084655729868800 * u ^ 6 * v ^ 8 - 8216378618354043552006144 * u ^ 7 * v ^ 7 - 803081867960520802304000 * u ^ 6 * v ^ 9 + 71580918103883583926042624 * u ^ 7 * v ^ 8 - 75823136046074838057484288 * u ^ 8 * v ^ 7 + 559966318668179046400000 * u ^ 6 * v ^ 10 - 123826645762382390047539200 * u ^ 7 * v ^ 9 + 2189462150748371295722799104 * u ^ 8 * v ^ 8 - 17101867893985105674240000 * u ^ 7 * v ^ 10 - 8103546071170501975631462400 * u ^ 8 * v ^ 9 + 31533261016346750685378772992 * u ^ 9 * v ^ 8 - 24715754755009282048000000 * u ^ 7 * v ^ 11 - 3679415873562165561524224000 * u ^ 8 * v ^ 10 - 297015898994962013040989437952 * u ^ 9 * v ^ 9 + 12205610674103244554240000000 * u ^ 8 * v ^ 11 - 156921724615485327497651814400 * u ^ 9 * v ^ 10 - 4589701503241692330149587976192 * u ^ 10 * v ^ 9 + 2554446288985510352089251840000 * u ^ 9 * v ^ 11 + 1596178981943575933038152908800 * u ^ 10 * v ^ 10 - 720909134694110738776064000000 * u ^ 9 * v ^ 12 + 161033872203076038497381908480000 * u ^ 10 * v ^ 11 - 19473552272696302352528431906816 * u ^ 11 * v ^ 10 - 223927901696992736542982144000000 * u ^ 10 * v ^ 12 + 5441861095398980794451997019340800 * u ^ 11 * v ^ 11 - 18899540591793049130675082362880000 * u ^ 11 * v ^ 12 + 78150754857528902824998433393213440 * u ^ 12 * v ^ 11 + 5493810057901941610659184640000000 * u ^ 11 * v ^ 13 - 683401763960739799540399895216128000 * u ^ 12 * v ^ 12 + 786172404194657720967187188940800000 * u ^ 12 * v ^ 13 - 8198798805671528230725094582779904000 * u ^ 13 * v ^ 12 + 27172930504608712179407161676267520000 * u ^ 13 * v ^ 13 + 275980256015367401427809654466936832000 * u ^ 14 * v ^ 13

def c5w_t3 {R : Type*} [CommRing R] (u v : R) : R :=
  -219520 * u * v + 2007040 * u * v ^ 2 - 91320320 * u ^ 2 * v ^ 2 - 545914880 * u ^ 2 * v ^ 3 + 1376829440 * u ^ 3 * v ^ 2 + 1006602813440 * u ^ 3 * v ^ 3 - 4323132047360 * u ^ 3 * v ^ 4 + 572761047040 * u ^ 4 * v ^ 3 + 520142559641600 * u ^ 4 * v ^ 4 - 2896627949895680 * u ^ 4 * v ^ 5 - 6392365753303040 * u ^ 5 * v ^ 4 - 525044200127856640 * u ^ 5 * v ^ 5 + 2306632372663091200 * u ^ 5 * v ^ 6 - 3240858943257313280 * u ^ 6 * v ^ 5 + 148260121083190968320 * u ^ 6 * v ^ 6 - 379820399120089088000 * u ^ 6 * v ^ 7 + 3463140522510851768320 * u ^ 7 * v ^ 6 - 20609160268153775718400 * u ^ 7 * v ^ 7 - 10581664171588321280000 * u ^ 7 * v ^ 8 - 815939975486824691793920 * u ^ 8 * v ^ 7 + 704893619776205619200000 * u ^ 8 * v ^ 8 + 6997036032859517747200000 * u ^ 8 * v ^ 9 + 38522385832157762289664000 * u ^ 9 * v ^ 8 + 310722956922245391319040000 * u ^ 9 * v ^ 9 - 427698412362074685440000000 * u ^ 9 * v ^ 10 + 10520276000223316978696192000 * u ^ 10 * v ^ 9 - 53594801161766268252979200000 * u ^ 10 * v ^ 10 - 1532593049941008457253519360000 * u ^ 11 * v ^ 10 + 2682524442334932427079680000000 * u ^ 11 * v ^ 11 + 60897301378546851095615897600000 * u ^ 12 * v ^ 11

def c5w_beta {R : Type*} [CommRing R] (u v : R) : R :=
  343 + 318304 * u * v + 5130496 * u ^ 2 * v - 149273600 * u ^ 2 * v ^ 2 - 2635845632 * u ^ 3 * v ^ 2 + 8710553600 * u ^ 3 * v ^ 3 - 518651248640 * u ^ 4 * v ^ 3 + 2337800192000 * u ^ 4 * v ^ 4 + 443673372262400 * u ^ 5 * v ^ 4 - 230183403520000 * u ^ 5 * v ^ 5 - 75768977686528000 * u ^ 6 * v ^ 5 + 4078849910374400000 * u ^ 7 * v ^ 6

lemma c5w_hn {R : Type*} [CommRing R] [Algebra ℤ R] (Da : Derivation ℤ R R) (u v : R)
    (hu : Da u = 0) (hv : Da v = -v) : Da (c5w_n u v) = c5w_dn u v := by
  unfold c5w_n c5w_dn
  (simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hu, hv, der_ofNat,
    Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]) <;> ring

lemma c5w_hm {R : Type*} [CommRing R] [Algebra ℤ R] (Db : Derivation ℤ R R) (u v : R)
    (hu : Db u = -u) (hv : Db v = v) : Db (c5w_m u v) = c5w_dm u v := by
  unfold c5w_m c5w_dm
  (simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hu, hv, der_ofNat,
    Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]) <;> ring

lemma c5w_hUa {R : Type*} [CommRing R] [Algebra ℤ R] (Da : Derivation ℤ R R) (u v : R)
    (hu : Da u = 0) (hv : Da v = -v) : Da (c5w_U u v) = c5w_dUa u v := by
  unfold c5w_U c5w_dUa
  (simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hu, hv, der_ofNat,
    Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]) <;> ring

lemma c5w_hUb {R : Type*} [CommRing R] [Algebra ℤ R] (Db : Derivation ℤ R R) (u v : R)
    (hu : Db u = -u) (hv : Db v = v) : Db (c5w_U u v) = c5w_dUb u v := by
  unfold c5w_U c5w_dUb
  (simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hu, hv, der_ofNat,
    Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]) <;> ring

lemma c5w_hVa {R : Type*} [CommRing R] [Algebra ℤ R] (Da : Derivation ℤ R R) (u v : R)
    (hu : Da u = 0) (hv : Da v = -v) : Da (c5w_V u v) = c5w_dVa u v := by
  unfold c5w_V c5w_dVa
  (simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hu, hv, der_ofNat,
    Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]) <;> ring

lemma c5w_hVb {R : Type*} [CommRing R] [Algebra ℤ R] (Db : Derivation ℤ R R) (u v : R)
    (hu : Db u = -u) (hv : Db v = v) : Db (c5w_V u v) = c5w_dVb u v := by
  unfold c5w_V c5w_dVb
  (simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hu, hv, der_ofNat,
    Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]) <;> ring

lemma c5w_poly {R : Type*} [CommRing R] (u v : R) :
    c5w_U u v * c5w_V u v * c5w_t1 u v + c5w_V u v * c5w_t2 u v + c5w_U u v * c5w_t3 u v =
      c5w_U u v ^ 2 * c5w_beta u v := by
  unfold c5w_U c5w_V c5w_t1 c5w_t2 c5w_t3 c5w_beta
  ring

lemma c5w_ht1 {R : Type*} [CommRing R] (u v : R) :
    c5w_t1 u v = coefA u v * c5w_n u v + coefB u v * c5w_dn u v + coefC u v * c5w_m u v + coefD u v * c5w_dm u v := by
  unfold c5w_t1 c5w_n c5w_dn c5w_m c5w_dm coefA coefB coefC coefD
  ring

lemma c5w_ht2 {R : Type*} [CommRing R] (u v : R) :
    c5w_t2 u v = -(coefB u v * c5w_n u v * c5w_dUa u v + coefD u v * c5w_m u v * c5w_dUb u v) := by
  unfold c5w_t2 c5w_n c5w_m c5w_dUa c5w_dUb coefB coefD
  ring

lemma c5w_ht3 {R : Type*} [CommRing R] (u v : R) :
    c5w_t3 u v = -(coefB u v * c5w_n u v * c5w_dVa u v + coefD u v * c5w_m u v * c5w_dVb u v) := by
  unfold c5w_t3 c5w_n c5w_m c5w_dVa c5w_dVb coefB coefD
  ring

lemma c5w_piece {R : Type*} [CommRing R] [Algebra ℤ R] (Da Db : Derivation ℤ R R) (u v W Z : R)
    (hau : Da u = 0) (hav : Da v = -v) (hbu : Db u = -u) (hbv : Db v = v)
    (hW : c5w_U u v * W = 1) (hZ : c5w_V u v * Z = 1) :
    Lop Da Db u v (c5w_n u v * W * Z) (c5w_m u v * W * Z) = c5w_beta u v * Z ^ 2 :=
  piece_gen Da Db u v _ _ _ _ _ _ _ _ _ _ W Z _ _ _ _
    (c5w_hn Da u v hau hav) (c5w_hm Db u v hbu hbv) (c5w_hUa Da u v hau hav) (c5w_hUb Db u v hbu hbv)
    (c5w_hVa Da u v hau hav) (c5w_hVb Db u v hbu hbv) hW hZ (c5w_poly u v) (c5w_ht1 u v)
    (c5w_ht2 u v) (c5w_ht3 u v)

-- The regular piece.

def reg_V1 {R : Type*} [CommRing R] (u v : R) : R :=
  1 - 32 * u * v - 20480 * u ^ 2 * v ^ 2

def reg_V2 {R : Type*} [CommRing R] (u v : R) : R :=
  1 - 28 * u - 128 * u ^ 2

def reg_n {R : Type*} [CommRing R] (u v : R) : R :=
  343 - 504896 * u * v - 70246400 * u ^ 2 * v ^ 2

def reg_m {R : Type*} [CommRing R] (u v : R) : R :=
  -896 + 323456 * u - 9433088 * u ^ 2

def reg_dn {R : Type*} [CommRing R] (u v : R) : R :=
  504896 * u * v + 140492800 * u ^ 2 * v ^ 2

def reg_dm {R : Type*} [CommRing R] (u v : R) : R :=
  -323456 * u + 18866176 * u ^ 2

def reg_dV1 {R : Type*} [CommRing R] (u v : R) : R :=
  32 * u * v + 40960 * u ^ 2 * v ^ 2

def reg_dV2 {R : Type*} [CommRing R] (u v : R) : R :=
  28 * u + 256 * u ^ 2

def reg_s1 {R : Type*} [CommRing R] (u v : R) : R :=
  -343 - 504896 * u * v + 4302592 * u ^ 2 * v - 185450496 * u ^ 2 * v ^ 2 - 68841472 * u ^ 3 * v ^ 2 + 40012349440 * u ^ 3 * v ^ 3 + 779836194816 * u ^ 4 * v ^ 3 + 7193231360000 * u ^ 4 * v ^ 4 - 172004548280320 * u ^ 5 * v ^ 4 - 36092757671936000 * u ^ 6 * v ^ 5

def reg_s2 {R : Type*} [CommRing R] (u v : R) : R :=
  21952 * u * v - 4917248 * u ^ 2 * v ^ 2 - 137682944 * u ^ 3 * v ^ 2 - 46171553792 * u ^ 3 * v ^ 3 + 30840979456 * u ^ 4 * v ^ 3 - 4200847114240 * u ^ 4 * v ^ 4 + 289587985383424 * u ^ 5 * v ^ 4 + 1123295009177600 * u ^ 5 * v ^ 5 + 26347713100513280 * u ^ 6 * v ^ 5 + 117853902602240000 * u ^ 6 * v ^ 6 - 7045306297561907200 * u ^ 7 * v ^ 6 - 739179677121249280000 * u ^ 8 * v ^ 7

def reg_s3 {R : Type*} [CommRing R] (u v : R) : R :=
  896 * v + 323456 * u * v - 46298112 * u ^ 2 * v - 11239424 * u ^ 2 * v ^ 2 + 932298752 * u ^ 3 * v + 157351936 * u ^ 3 * v ^ 2 + 6037176320 * u ^ 4 * v + 175132704768 * u ^ 4 * v ^ 2 - 4450452242432 * u ^ 5 * v ^ 2 - 30292135903232 * u ^ 6 * v ^ 2

def reg_s4 {R : Type*} [CommRing R] (u v : R) : R :=
  -50176 * u * v + 19059712 * u ^ 2 * v - 850554880 * u ^ 3 * v + 314703872 * u ^ 3 * v ^ 2 + 3064463360 * u ^ 4 * v - 119542513664 * u ^ 4 * v ^ 2 + 181651111936 * u ^ 5 * v + 5334680207360 * u ^ 5 * v ^ 2 + 618206855168 * u ^ 6 * v - 19220314193920 * u ^ 6 * v ^ 2 - 1139315774062592 * u ^ 7 * v ^ 2 - 3877393395613696 * u ^ 8 * v ^ 2

lemma reg_hn {R : Type*} [CommRing R] [Algebra ℤ R] (Da : Derivation ℤ R R) (u v : R)
    (hu : Da u = 0) (hv : Da v = -v) : Da (reg_n u v) = reg_dn u v := by
  unfold reg_n reg_dn
  (simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hu, hv, der_ofNat,
    Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]) <;> ring

lemma reg_hm {R : Type*} [CommRing R] [Algebra ℤ R] (Db : Derivation ℤ R R) (u v : R)
    (hu : Db u = -u) (hv : Db v = v) : Db (reg_m u v) = reg_dm u v := by
  unfold reg_m reg_dm
  (simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hu, hv, der_ofNat,
    Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]) <;> ring

lemma reg_h1 {R : Type*} [CommRing R] [Algebra ℤ R] (Da : Derivation ℤ R R) (u v : R)
    (hu : Da u = 0) (hv : Da v = -v) : Da (reg_V1 u v) = reg_dV1 u v := by
  unfold reg_V1 reg_dV1
  (simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hu, hv, der_ofNat,
    Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]) <;> ring

lemma reg_h2 {R : Type*} [CommRing R] [Algebra ℤ R] (Db : Derivation ℤ R R) (u v : R)
    (hu : Db u = -u) (hv : Db v = v) : Db (reg_V2 u v) = reg_dV2 u v := by
  unfold reg_V2 reg_dV2
  (simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hu, hv, der_ofNat,
    Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]) <;> ring

lemma reg_hs1 {R : Type*} [CommRing R] (u v : R) : reg_s1 u v = coefA u v * reg_n u v + coefB u v * reg_dn u v := by
  unfold reg_s1 reg_n reg_dn coefA coefB
  ring

lemma reg_hs2 {R : Type*} [CommRing R] (u v : R) : reg_s2 u v = -(coefB u v * reg_n u v * reg_dV1 u v) := by
  unfold reg_s2 reg_n reg_dV1 coefB
  ring

lemma reg_hs3 {R : Type*} [CommRing R] (u v : R) : reg_s3 u v = coefC u v * reg_m u v + coefD u v * reg_dm u v := by
  unfold reg_s3 reg_m reg_dm coefC coefD
  ring

lemma reg_hs4 {R : Type*} [CommRing R] (u v : R) : reg_s4 u v = -(coefD u v * reg_m u v * reg_dV2 u v) := by
  unfold reg_s4 reg_m reg_dV2 coefD
  ring

lemma reg_piece {R : Type*} [CommRing R] [Algebra ℤ R] (Da Db : Derivation ℤ R R) (u v Z1 Z2 : R)
    (hau : Da u = 0) (hav : Da v = -v) (hbu : Db u = -u) (hbv : Db v = v)
    (hZ1 : reg_V1 u v * Z1 = 1) (hZ2 : reg_V2 u v * Z2 = 1) :
    Lop Da Db u v (reg_n u v * Z1) (reg_m u v * Z2) =
      Z1 * reg_s1 u v + Z1 ^ 2 * reg_s2 u v + Z2 * reg_s3 u v + Z2 ^ 2 * reg_s4 u v :=
  piece0_gen Da Db u v _ _ _ _ _ _ _ _ Z1 Z2 _ _ _ _
    (reg_hn Da u v hau hav) (reg_hm Db u v hbu hbv) (reg_h1 Da u v hau hav) (reg_h2 Db u v hbu hbv)
    hZ1 hZ2 (reg_hs1 u v) (reg_hs2 u v) (reg_hs3 u v) (reg_hs4 u v)

def red_y4 {R : Type*} [CommRing R] (u v : R) : R :=
  -896 * v - 550144 * u * v + 8555008 * u ^ 2 * v + 81485824 * u ^ 2 * v ^ 2 - 1730068480 * u ^ 3 * v ^ 2 - 75593154560 * u ^ 4 * v ^ 2

def red_y1 {R : Type*} [CommRing R] (u v : R) : R :=
  343 + 482944 * u * v + 5130496 * u ^ 2 * v + 56197120 * u ^ 2 * v ^ 2 - 173207552 * u ^ 3 * v ^ 2 - 995812966400 * u ^ 4 * v ^ 3

lemma red4 {R : Type*} [CommRing R] (u v : R) : gam_beta u v + c5r_beta u v = red_y4 u v * (1 + 4 * u) := by
  unfold gam_beta c5r_beta red_y4
  ring

lemma red1 {R : Type*} [CommRing R] (u v : R) : c5w_beta u v = red_y1 u v * (1 - 160 * (u * v)) ^ 3 := by
  unfold c5w_beta red_y1
  ring

lemma final_poly {R : Type*} [CommRing R] (u v : R) :
    reg_s1 u v * (1 - 160 * (u * v)) * (1 + 128 * (u * v)) * (1 - 32 * u) ^ 2 * (1 + 4 * u) ^ 2 +
      reg_s2 u v * (1 - 32 * u) ^ 2 * (1 + 4 * u) ^ 2 +
      reg_s3 u v * (1 - 160 * (u * v)) ^ 2 * (1 + 128 * (u * v)) ^ 2 * (1 - 32 * u) * (1 + 4 * u) +
      reg_s4 u v * (1 - 160 * (u * v)) ^ 2 * (1 + 128 * (u * v)) ^ 2 +
      red_y4 u v * (1 - 160 * (u * v)) ^ 2 * (1 + 128 * (u * v)) ^ 2 * (1 - 32 * u) ^ 2 * (1 + 4 * u) +
      red_y1 u v * (1 - 160 * (u * v)) * (1 + 128 * (u * v)) ^ 2 * (1 - 32 * u) ^ 2 * (1 + 4 * u) ^ 2 =
      (1 - 160 * (u * v)) ^ 2 * (1 + 128 * (u * v)) ^ 2 * (1 - 32 * u) ^ 2 * (1 + 4 * u) ^ 2 * (210432 * (u * v) * (1 - 6272 * u ^ 2 * v) - 414720 * (u * v)) := by
  unfold reg_s1 reg_s2 reg_s3 reg_s4 red_y4 red_y1
  ring

/-- The two components of the certificate (768 times the rational one, in the scaled variables). -/
def certG {R : Type*} [CommRing R] (u v Z160 Z128 Z4 WG W5 WN : R) : R :=
  reg_n u v * (Z160 * Z128) + gam_n u v * WG * Z4 + c5r_n u v * W5 * Z4 + c5w_n u v * WN * Z160 ^ 2

def certH {R : Type*} [CommRing R] (u v Z160 Z32 Z4 WG W5 WN : R) : R :=
  reg_m u v * (Z32 * Z4) + gam_m u v * WG * Z4 + c5r_m u v * W5 * Z4 + c5w_m u v * WN * Z160 ^ 2

theorem cert {R : Type*} [CommRing R] [Algebra ℤ R] (Da Db : Derivation ℤ R R) (u v : R) (Z160 Z128 Z32 Z4 WG W5 WN : R)
    (hau : Da u = 0) (hav : Da v = -v) (hbu : Db u = -u) (hbv : Db v = v)
    (h160 : (1 - 160 * (u * v)) * Z160 = 1) (h128 : (1 + 128 * (u * v)) * Z128 = 1)
    (h32 : (1 - 32 * u) * Z32 = 1) (h4 : (1 + 4 * u) * Z4 = 1)
    (hG : gam_U u v * WG = 1) (h5 : c5r_U u v * W5 = 1) (hN : c5w_U u v * WN = 1) :
    Lop Da Db u v (certG u v Z160 Z128 Z4 WG W5 WN) (certH u v Z160 Z32 Z4 WG W5 WN) =
      (210432 * (u * v) * (1 - 6272 * u ^ 2 * v) - 414720 * (u * v)) := by
  have hq1 : reg_V1 u v * (Z160 * Z128) = 1 := by
    unfold reg_V1
    linear_combination ((1 + 128 * (u * v)) * Z128) * h160 + h128
  have hq2 : reg_V2 u v * (Z32 * Z4) = 1 := by
    unfold reg_V2
    linear_combination ((1 + 4 * u) * Z4) * h32 + h4
  have hs : c5w_V u v * Z160 ^ 2 = 1 := by
    unfold c5w_V
    linear_combination ((1 - 160 * (u * v)) * Z160 + 1) * h160
  have h4g : gam_V u v * Z4 = 1 := by
    unfold gam_V
    linear_combination h4
  have h4r : c5r_V u v * Z4 = 1 := by
    unfold c5r_V
    linear_combination h4
  unfold certG certH
  rw [Lop_add, Lop_add, Lop_add, reg_piece Da Db u v _ _ hau hav hbu hbv hq1 hq2,
    gam_piece Da Db u v WG Z4 hau hav hbu hbv hG h4g, c5r_piece Da Db u v W5 Z4 hau hav hbu hbv h5 h4r,
    c5w_piece Da Db u v WN _ hau hav hbu hbv hN hs]
  have key := final_combo (1 - 160 * (u * v)) (1 + 128 * (u * v)) (1 - 32 * u) (1 + 4 * u) Z160 Z128 Z32 Z4
    (reg_s1 u v) (reg_s2 u v) (reg_s3 u v) (reg_s4 u v) (red_y4 u v) (red_y1 u v)
    (210432 * (u * v) * (1 - 6272 * u ^ 2 * v) - 414720 * (u * v)) h160 h128 h32 h4 (final_poly u v)
  have r4 := red4 u v
  have r1 := red1 u v
  linear_combination key + (Z4 ^ 2) * r4 + (red_y4 u v * Z4) * h4 + (Z160 ^ 4) * r1 +
    (red_y1 u v * Z160 * (((1 - 160 * (u * v)) * Z160) ^ 2 + (1 - 160 * (u * v)) * Z160 + 1)) * h160

def third_MG {R : Type*} [CommRing R] (u v : R) : R :=
  -24864 * v + 208544 * v ^ 2 - 181888 * u * v - 422912 * v ^ 3 + 55761664 * u * v ^ 2 - 3584 * u ^ 2 * v - 352436224 * u * v ^ 3 + 866840576 * u ^ 2 * v ^ 2 + 1304576 * u ^ 3 * v + 452788224 * u * v ^ 4 - 33721569280 * u ^ 2 * v ^ 3 + 4510765056 * u ^ 3 * v ^ 2 + 157430611968 * u ^ 2 * v ^ 4 - 716197773312 * u ^ 3 * v ^ 3 + 7688970240 * u ^ 4 * v ^ 2 - 151278059520 * u ^ 2 * v ^ 5 + 9382080282624 * u ^ 3 * v ^ 4 - 4594001707008 * u ^ 4 * v ^ 3 - 25540235886592 * u ^ 3 * v ^ 5 + 242423765663744 * u ^ 4 * v ^ 4 - 8985232277504 * u ^ 5 * v ^ 3 + 15549123788800 * u ^ 3 * v ^ 6 - 1196761536266240 * u ^ 4 * v ^ 5 + 1687727732948992 * u ^ 5 * v ^ 4 + 113611951308800 * u ^ 4 * v ^ 6 - 34919586029633536 * u ^ 5 * v ^ 5 + 3432745237741568 * u ^ 6 * v ^ 4 + 1383918993408000 * u ^ 4 * v ^ 7 - 4870818928525312 * u ^ 5 * v ^ 6 - 250754400572669952 * u ^ 6 * v ^ 5 + 425461795730227200 * u ^ 5 * v ^ 7 + 97007151939059712 * u ^ 6 * v ^ 6 - 514513572483563520 * u ^ 7 * v ^ 5 - 376110286110720000 * u ^ 5 * v ^ 8 + 22259515451517173760 * u ^ 6 * v ^ 7 + 705641026978578432 * u ^ 7 * v ^ 6 - 45048391549321216000 * u ^ 6 * v ^ 8 + 604570939765387427840 * u ^ 7 * v ^ 7 + 945554908688416768 * u ^ 8 * v ^ 6 + 19818697090662400000 * u ^ 6 * v ^ 9 - 2683376808977078681600 * u ^ 7 * v ^ 8 + 4277650344516612259840 * u ^ 8 * v ^ 7 + 1433911596689653760000 * u ^ 7 * v ^ 9 - 70468056012382692966400 * u ^ 8 * v ^ 8 + 8754574244059660943360 * u ^ 9 * v ^ 7 + 106723768495612362752000 * u ^ 8 * v ^ 9 - 484401108979735225958400 * u ^ 9 * v ^ 8 + 2632474849312273072128000 * u ^ 9 * v ^ 9 - 970704404191701997977600 * u ^ 10 * v ^ 8 + 17436952911419422015488000 * u ^ 10 * v ^ 9 + 34111748217468797059072000 * u ^ 11 * v ^ 9

def third_MH {R : Type*} [CommRing R] (u v : R) : R :=
  -24864 + 208544 * v + 596736 * u - 422912 * v ^ 2 - 47967360 * u * v + 5967360 * u ^ 2 + 215720960 * u * v ^ 2 + 1240239616 * u ^ 2 * v + 12730368 * u ^ 3 - 17203200 * u * v ^ 3 + 22346039296 * u ^ 2 * v ^ 2 + 3505080320 * u ^ 3 * v - 127670222848 * u ^ 2 * v ^ 3 - 233483436032 * u ^ 3 * v ^ 2 - 26814283776 * u ^ 4 * v + 70721208320 * u ^ 2 * v ^ 4 - 5411706503168 * u ^ 3 * v ^ 3 - 19327700697088 * u ^ 4 * v ^ 2 - 71469891584 * u ^ 5 * v + 20716381536256 * u ^ 3 * v ^ 4 - 70637678755840 * u ^ 4 * v ^ 3 - 85063001440256 * u ^ 5 * v ^ 2 - 13981292953600 * u ^ 3 * v ^ 5 + 1310446153891840 * u ^ 4 * v ^ 4 + 8762245290917888 * u ^ 5 * v ^ 3 - 51449690062848 * u ^ 6 * v ^ 2 - 1201739399168000 * u ^ 4 * v ^ 5 + 21503022337097728 * u ^ 5 * v ^ 4 + 96181595756560384 * u ^ 6 * v ^ 3 + 710280216576000 * u ^ 4 * v ^ 6 - 190686761322545152 * u ^ 5 * v ^ 5 - 1499047147763400704 * u ^ 6 * v ^ 4 + 241264379952103424 * u ^ 7 * v ^ 3 + 47208455156531200 * u ^ 5 * v ^ 6 - 3136167622916177920 * u ^ 6 * v ^ 5 - 37216618753776680960 * u ^ 7 * v ^ 4 + 10222022164480000 * u ^ 5 * v ^ 7 + 8917891165076848640 * u ^ 6 * v ^ 6 + 110488756446696570880 * u ^ 7 * v ^ 5 - 123820077536090521600 * u ^ 8 * v ^ 4 - 4091935601983488000 * u ^ 6 * v ^ 7 + 424175497048489984000 * u ^ 7 * v ^ 6 + 6856441383047596605440 * u ^ 8 * v ^ 5 + 162097532385414348800 * u ^ 7 * v ^ 7 - 3363213991557359206400 * u ^ 8 * v ^ 6 + 25504873198306367373312 * u ^ 9 * v ^ 5 - 27292564914465406976000 * u ^ 8 * v ^ 7 - 617554716322282917068800 * u ^ 9 * v ^ 6 + 59106425958511411200000 * u ^ 9 * v ^ 7 - 2391497757601057042595840 * u ^ 10 * v ^ 6 + 22024753415222422667264000 * u ^ 10 * v ^ 7 + 85360857711277839168307200 * u ^ 11 * v ^ 7

def third_gn {R : Type*} [CommRing R] (u v : R) : R :=
  -184576 * u * v + 1845760 * u ^ 2 * v + 10336256 * u ^ 3 * v

def third_gm {R : Type*} [CommRing R] (u v : R) : R :=
  -53157888 * u ^ 2 * v + 744210432 * u ^ 3 * v

lemma third_polyG {R : Type*} [CommRing R] (u v : R) :
    reg_n u v * (c5r_U u v * (1 + 4 * u)) * (c5w_U u v * (1 - 160 * (u * v)) ^ 2) + c5r_n u v * ((1 - 160 * (u * v)) * (1 + 128 * (u * v))) * (c5w_U u v * (1 - 160 * (u * v)) ^ 2) + c5w_n u v * ((1 - 160 * (u * v)) * (1 + 128 * (u * v))) * (c5r_U u v * (1 + 4 * u)) = 3 * third_MG u v := by
  unfold reg_n c5r_n c5w_n c5r_U c5w_U third_MG
  ring

lemma third_polyH {R : Type*} [CommRing R] (u v : R) :
    reg_m u v * (c5r_U u v * (1 + 4 * u)) * (c5w_U u v * (1 - 160 * (u * v)) ^ 2) + c5r_m u v * ((1 - 32 * u) * (1 + 4 * u)) * (c5w_U u v * (1 - 160 * (u * v)) ^ 2) +
      c5w_m u v * ((1 - 32 * u) * (1 + 4 * u)) * (c5r_U u v * (1 + 4 * u)) = 3 * third_MH u v := by
  unfold reg_m c5r_m c5w_m c5r_U c5w_U third_MH
  ring

lemma third_g {R : Type*} [CommRing R] (u v : R) : gam_n u v = 3 * third_gn u v := by
  unfold gam_n third_gn
  ring

lemma third_h {R : Type*} [CommRing R] (u v : R) : gam_m u v = 3 * third_gm u v := by
  unfold gam_m third_gm
  ring

/-- One third of the certificate. -/
def certG3 {R : Type*} [CommRing R] (u v Z160 Z128 Z4 WG W5 WN : R) : R :=
  third_gn u v * WG * Z4 + third_MG u v * ((Z160 * Z128) * (W5 * Z4) * (WN * Z160 ^ 2))

def certH3 {R : Type*} [CommRing R] (u v Z160 Z32 Z4 WG W5 WN : R) : R :=
  third_gm u v * WG * Z4 + third_MH u v * ((Z32 * Z4) * (W5 * Z4) * (WN * Z160 ^ 2))

theorem certG_three {R : Type*} [CommRing R] (u v : R) (Z160 Z128 Z32 Z4 WG W5 WN : R)
    (h160 : (1 - 160 * (u * v)) * Z160 = 1) (h128 : (1 + 128 * (u * v)) * Z128 = 1)
    (h32 : (1 - 32 * u) * Z32 = 1) (h4 : (1 + 4 * u) * Z4 = 1)
    (hG : gam_U u v * WG = 1) (h5 : c5r_U u v * W5 = 1) (hN : c5w_U u v * WN = 1) :
    certG u v Z160 Z128 Z4 WG W5 WN = 3 * certG3 u v Z160 Z128 Z4 WG W5 WN := by
  have hA : ((1 - 160 * (u * v)) * (1 + 128 * (u * v))) * (Z160 * Z128) = 1 := by
    linear_combination ((1 + 128 * (u * v)) * Z128) * h160 + h128
  have hB : (c5r_U u v * (1 + 4 * u)) * (W5 * Z4) = 1 := by
    linear_combination ((1 + 4 * u) * Z4) * h5 + h4
  have hC : (c5w_U u v * (1 - 160 * (u * v)) ^ 2) * (WN * Z160 ^ 2) = 1 := by
    linear_combination (((1 - 160 * (u * v)) * Z160) ^ 2) * hN + ((1 - 160 * (u * v)) * Z160 + 1) * h160
  have key := sum3 ((1 - 160 * (u * v)) * (1 + 128 * (u * v))) (c5r_U u v * (1 + 4 * u)) (c5w_U u v * (1 - 160 * (u * v)) ^ 2) (Z160 * Z128) (W5 * Z4) (WN * Z160 ^ 2)
    (reg_n u v) (c5r_n u v) (c5w_n u v) (third_MG u v) hA hB hC (third_polyG u v)
  have hg := third_g u v
  unfold certG certG3
  linear_combination key + (WG * Z4) * hg

theorem certH_three {R : Type*} [CommRing R] (u v : R) (Z160 Z128 Z32 Z4 WG W5 WN : R)
    (h160 : (1 - 160 * (u * v)) * Z160 = 1) (h128 : (1 + 128 * (u * v)) * Z128 = 1)
    (h32 : (1 - 32 * u) * Z32 = 1) (h4 : (1 + 4 * u) * Z4 = 1)
    (hG : gam_U u v * WG = 1) (h5 : c5r_U u v * W5 = 1) (hN : c5w_U u v * WN = 1) :
    certH u v Z160 Z32 Z4 WG W5 WN = 3 * certH3 u v Z160 Z32 Z4 WG W5 WN := by
  have hA : ((1 - 32 * u) * (1 + 4 * u)) * (Z32 * Z4) = 1 := by
    linear_combination ((1 + 4 * u) * Z4) * h32 + h4
  have hB : (c5r_U u v * (1 + 4 * u)) * (W5 * Z4) = 1 := by
    linear_combination ((1 + 4 * u) * Z4) * h5 + h4
  have hC : (c5w_U u v * (1 - 160 * (u * v)) ^ 2) * (WN * Z160 ^ 2) = 1 := by
    linear_combination (((1 - 160 * (u * v)) * Z160) ^ 2) * hN + ((1 - 160 * (u * v)) * Z160 + 1) * h160
  have key := sum3 ((1 - 32 * u) * (1 + 4 * u)) (c5r_U u v * (1 + 4 * u)) (c5w_U u v * (1 - 160 * (u * v)) ^ 2) (Z32 * Z4) (W5 * Z4) (WN * Z160 ^ 2)
    (reg_m u v) (c5r_m u v) (c5w_m u v) (third_MH u v) hA hB hC (third_polyH u v)
  have hh := third_h u v
  unfold certH certH3
  linear_combination key + (WG * Z4) * hh

end

section

open OMA.S_oeis_a336982 MvPowerSeries

-- Power series in two variables u = X 0, v = X 1 over the integers.

/-- The exponent of the monomial u^m v^k. -/
noncomputable def idx (m k : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 m + Finsupp.single 1 k

lemma idx_zero (m k : ℕ) : idx m k 0 = m := by simp [idx]

lemma idx_one (m k : ℕ) : idx m k 1 = k := by simp [idx]

lemma idx_eta (d : Fin 2 →₀ ℕ) : idx (d 0) (d 1) = d := by
  ext i
  fin_cases i
  · exact idx_zero _ _
  · exact idx_one _ _

lemma idx_succ_left (m k : ℕ) : idx (m + 1) k = Finsupp.single 0 1 + idx m k := by
  ext i
  fin_cases i <;> simp [idx] <;> omega

lemma idx_succ_right (m k : ℕ) : idx m (k + 1) = Finsupp.single 1 1 + idx m k := by
  ext i
  fin_cases i <;> simp [idx] <;> omega

lemma coeff_u_mul_succ (m k : ℕ) (f : MvPowerSeries (Fin 2) ℤ) :
    coeff (idx (m + 1) k) ((X 0 : MvPowerSeries (Fin 2) ℤ) * f) = coeff (idx m k) f := by
  rw [X_def, idx_succ_left, coeff_add_monomial_mul, one_mul]

lemma coeff_v_mul_succ (m k : ℕ) (f : MvPowerSeries (Fin 2) ℤ) :
    coeff (idx m (k + 1)) ((X 1 : MvPowerSeries (Fin 2) ℤ) * f) = coeff (idx m k) f := by
  rw [X_def, idx_succ_right, coeff_add_monomial_mul, one_mul]

lemma coeff_u_mul_zero (k : ℕ) (f : MvPowerSeries (Fin 2) ℤ) :
    coeff (idx 0 k) ((X 0 : MvPowerSeries (Fin 2) ℤ) * f) = 0 := by
  rw [X_def, coeff_monomial_mul, if_neg]
  intro h
  have h0 := h 0
  simp [idx] at h0

lemma coeff_v_mul_zero (m : ℕ) (f : MvPowerSeries (Fin 2) ℤ) :
    coeff (idx m 0) ((X 1 : MvPowerSeries (Fin 2) ℤ) * f) = 0 := by
  rw [X_def, coeff_monomial_mul, if_neg]
  intro h
  have h0 := h 1
  simp [idx] at h0

lemma coeff_X_mul_pderiv (i : Fin 2) (d : Fin 2 →₀ ℕ) (f : MvPowerSeries (Fin 2) ℤ) :
    coeff d ((X i : MvPowerSeries (Fin 2) ℤ) * pderiv ℤ i f) = (d i : ℤ) * coeff d f := by
  rw [X_def, coeff_monomial_mul]
  split_ifs with h
  · rw [coeff_pderiv, one_mul]
    have h1 : 1 ≤ d i := by simpa using h i
    have e : d - Finsupp.single i 1 + Finsupp.single i 1 = d := tsub_add_cancel_of_le h
    rw [e]
    have e2 : (((d - Finsupp.single i 1 : Fin 2 →₀ ℕ) i : ℕ) : ℤ) + 1 = (d i : ℤ) := by
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
      omega
    rw [e2]
    ring
  · have h1 : d i = 0 := by
      by_contra hne
      apply h
      intro j
      by_cases hj : j = i
      · subst hj
        simp
        omega
      · simp [Finsupp.single_eq_of_ne hj]
    rw [h1]
    simp

/-- theta_a = a d/da, which is -v d/dv in the variables u = 1/b, v = b/a. -/
noncomputable def Da : Derivation ℤ (MvPowerSeries (Fin 2) ℤ) (MvPowerSeries (Fin 2) ℤ) :=
  -((X 1 : MvPowerSeries (Fin 2) ℤ) • pderiv ℤ 1)

/-- theta_b = b d/db, which is v d/dv - u d/du. -/
noncomputable def Db : Derivation ℤ (MvPowerSeries (Fin 2) ℤ) (MvPowerSeries (Fin 2) ℤ) :=
  (X 1 : MvPowerSeries (Fin 2) ℤ) • pderiv ℤ 1 - (X 0 : MvPowerSeries (Fin 2) ℤ) • pderiv ℤ 0

lemma Da_apply (f : MvPowerSeries (Fin 2) ℤ) :
    Da f = -((X 1 : MvPowerSeries (Fin 2) ℤ) * pderiv ℤ 1 f) := by
  rfl

lemma Db_apply (f : MvPowerSeries (Fin 2) ℤ) :
    Db f = (X 1 : MvPowerSeries (Fin 2) ℤ) * pderiv ℤ 1 f -
      (X 0 : MvPowerSeries (Fin 2) ℤ) * pderiv ℤ 0 f := by
  rfl

lemma Da_u : Da (X 0 : MvPowerSeries (Fin 2) ℤ) = 0 := by
  rw [Da_apply, pderiv_X_of_ne (by decide), mul_zero, neg_zero]

lemma Da_v : Da (X 1 : MvPowerSeries (Fin 2) ℤ) = -X 1 := by
  rw [Da_apply, pderiv_X_self, mul_one]

lemma Db_u : Db (X 0 : MvPowerSeries (Fin 2) ℤ) = -X 0 := by
  rw [Db_apply, pderiv_X_of_ne (by decide), pderiv_X_self, mul_zero, mul_one, zero_sub]

lemma Db_v : Db (X 1 : MvPowerSeries (Fin 2) ℤ) = X 1 := by
  rw [Db_apply, pderiv_X_self, pderiv_X_of_ne (by decide), mul_zero, mul_one, sub_zero]

lemma coeff_Da (m k : ℕ) (f : MvPowerSeries (Fin 2) ℤ) :
    coeff (idx m k) (Da f) = -(k : ℤ) * coeff (idx m k) f := by
  rw [Da_apply, map_neg, coeff_X_mul_pderiv, idx_one]
  ring

lemma coeff_Db (m k : ℕ) (f : MvPowerSeries (Fin 2) ℤ) :
    coeff (idx m k) (Db f) = ((k : ℤ) - m) * coeff (idx m k) f := by
  rw [Db_apply, map_sub, coeff_X_mul_pderiv, coeff_X_mul_pderiv, idx_one, idx_zero]
  ring

/-- The generating series xi = sum X8_p Y_q u^(p+q) v^p, with X8_p = 8^p T_p(2,81), Y_q = T_q(14,81). -/
noncomputable def xi : MvPowerSeries (Fin 2) ℤ :=
  fun d => if d 1 ≤ d 0 then X8 (d 1) * T (d 0 - d 1) 14 81 else 0

lemma coeff_xi (m k : ℕ) :
    coeff (idx m k) xi = if k ≤ m then X8 k * T (m - k) 14 81 else 0 := by
  rw [coeff_apply]
  simp only [xi, idx_zero, idx_one]

lemma coeff_ofNat_mul (d : Fin 2 →₀ ℕ) (n : ℕ) [n.AtLeastTwo] (F : MvPowerSeries (Fin 2) ℤ) :
    coeff d ((OfNat.ofNat n : MvPowerSeries (Fin 2) ℤ) * F) = (OfNat.ofNat n : ℤ) * coeff d F := by
  have e : (OfNat.ofNat n : MvPowerSeries (Fin 2) ℤ) = C (OfNat.ofNat n : ℤ) := (map_ofNat C n).symm
  rw [e, coeff_C_mul]

/-- From the recurrence of X8: theta_a (q1 xi) = (16 uv + 20480 (uv)^2) xi. -/
lemma pde_a : Da ((1 - 160 * (X 0 * X 1)) * (1 + 128 * (X 0 * X 1)) * xi) =
    (16 * (X 0 * X 1) + 20480 * (X 0 * X 1) ^ 2) * xi := by
  have e1 : (1 - 160 * (X 0 * X 1)) * (1 + 128 * (X 0 * X 1)) * xi =
      xi - 32 * (X 0 * (X 1 * xi)) - 20480 * (X 0 * (X 1 * (X 0 * (X 1 * xi)))) := by ring
  have e2 : (16 * (X 0 * X 1) + 20480 * (X 0 * X 1) ^ 2) * xi =
      16 * (X 0 * (X 1 * xi)) + 20480 * (X 0 * (X 1 * (X 0 * (X 1 * xi)))) := by ring
  rw [e1, e2]
  ext d
  rw [← idx_eta d]
  generalize d 0 = m
  generalize d 1 = k
  rw [coeff_Da]
  simp only [map_sub, map_add]
  rw [coeff_ofNat_mul, coeff_ofNat_mul, coeff_ofNat_mul]
  rcases k with _ | _ | k
  · simp [coeff_v_mul_zero, coeff_u_mul_zero]
    rcases m with _ | m
    · simp [coeff_u_mul_zero]
    · simp [coeff_u_mul_succ, coeff_v_mul_zero]
  · rcases m with _ | m
    · simp [coeff_u_mul_zero, coeff_xi]
    · rw [coeff_u_mul_succ, coeff_v_mul_succ, coeff_xi, coeff_xi]
      rcases m with _ | m
      · simp [coeff_u_mul_zero, T_zero, T_one, X8_zero, X8_one]
        try ring
      · simp [coeff_u_mul_succ, coeff_v_mul_zero, T_zero, T_one, X8_zero, X8_one]
        try ring
  · rcases m with _ | _ | m
    · simp [coeff_u_mul_zero, coeff_xi]
    · simp [coeff_u_mul_succ, coeff_v_mul_succ, coeff_u_mul_zero, coeff_xi]
    · simp only [coeff_u_mul_succ, coeff_v_mul_succ, coeff_xi]
      have hr := X8_rec3 k
      by_cases hkm : k ≤ m
      · have e3 : m + 1 + 1 - (k + 1 + 1) = m - k := by omega
        have e4 : m + 1 - (k + 1) = m - k := by omega
        rw [if_pos (by omega), if_pos (by omega), if_pos hkm, e3, e4]
        push_cast
        linear_combination (-(T (m - k) 14 81)) * hr
      · rw [if_neg (by omega), if_neg (by omega), if_neg hkm]
        ring

/-- From the recurrence of Y_k = T_k(14,81): theta_b (q2 xi) = (14 u + 128 u^2) xi. -/
lemma pde_b : Db ((1 - 28 * X 0 - 128 * X 0 ^ 2) * xi) = (14 * X 0 + 128 * X 0 ^ 2) * xi := by
  have e1 : (1 - 28 * X 0 - 128 * X 0 ^ 2) * xi =
      xi - 28 * (X 0 * xi) - 128 * (X 0 * (X 0 * xi)) := by ring
  have e2 : (14 * X 0 + 128 * X 0 ^ 2) * xi = 14 * (X 0 * xi) + 128 * (X 0 * (X 0 * xi)) := by ring
  rw [e1, e2]
  ext d
  rw [← idx_eta d]
  generalize d 0 = m
  generalize d 1 = k
  rw [coeff_Db]
  simp only [map_sub, map_add]
  rw [coeff_ofNat_mul, coeff_ofNat_mul, coeff_ofNat_mul]
  rcases m with _ | _ | m
  · simp [coeff_u_mul_zero, coeff_xi]
    intro hk
    subst hk
    simp
  · rw [coeff_u_mul_succ, coeff_u_mul_succ, coeff_u_mul_zero, coeff_xi, coeff_xi]
    rcases k with _ | _ | k
    · simp [T_zero, T_one, X8_zero]
    · simp
    · simp
  · rw [coeff_u_mul_succ, coeff_u_mul_succ, coeff_u_mul_succ, coeff_xi, coeff_xi, coeff_xi]
    by_cases hkm : k ≤ m
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkm
      have hr := T_rec3 14 81 j
      have e3 : k + j + 1 + 1 - k = j + 2 := by omega
      have e4 : k + j + 1 - k = j + 1 := by omega
      have e5 : k + j - k = j := by omega
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), e3, e4, e5]
      push_cast
      linear_combination (-(X8 k)) * hr
    · by_cases hk1 : k = m + 1
      · subst hk1
        rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)]
        have e3 : m + 1 + 1 - (m + 1) = 1 := by omega
        have e4 : m + 1 - (m + 1) = 0 := by omega
        rw [e3, e4, T_zero, T_one]
        push_cast
        ring
      · by_cases hk2 : k = m + 2
        · subst hk2
          rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]
          push_cast
          ring
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          ring

/-- Integration by parts in a: the coefficient of v^(n+1) vanishes. -/
lemma ibp_a (G : MvPowerSeries (Fin 2) ℤ) (n m : ℕ) :
    coeff (idx m (n + 1)) (((1 - 16 * (X 0 * X 1)) * G +
      (1 - 160 * (X 0 * X 1)) * (1 + 128 * (X 0 * X 1)) * (C (n : ℤ) * G + Da G)) * xi) = 0 := by
  have key : ((1 - 16 * (X 0 * X 1)) * G +
      (1 - 160 * (X 0 * X 1)) * (1 + 128 * (X 0 * X 1)) * (C (n : ℤ) * G + Da G)) * xi =
      C ((n : ℤ) + 1) * (G * ((1 - 160 * (X 0 * X 1)) * (1 + 128 * (X 0 * X 1)) * xi)) +
        Da (G * ((1 - 160 * (X 0 * X 1)) * (1 + 128 * (X 0 * X 1)) * xi)) := by
    rw [Derivation.leibniz, pde_a, map_add, map_one]
    simp only [smul_eq_mul]
    ring
  rw [key, map_add, coeff_Da, coeff_C_mul]
  push_cast
  ring

/-- Integration by parts in b: the coefficient of u^(k+n+1) v^k vanishes. -/
lemma ibp_b (H : MvPowerSeries (Fin 2) ℤ) (n k : ℕ) :
    coeff (idx (k + n + 1) k) (((1 - 14 * X 0) * H +
      (1 - 28 * X 0 - 128 * X 0 ^ 2) * (Db H + C (n : ℤ) * H)) * xi) = 0 := by
  have key : ((1 - 14 * X 0) * H + (1 - 28 * X 0 - 128 * X 0 ^ 2) * (Db H + C (n : ℤ) * H)) * xi =
      C ((n : ℤ) + 1) * (H * ((1 - 28 * X 0 - 128 * X 0 ^ 2) * xi)) +
        Db (H * ((1 - 28 * X 0 - 128 * X 0 ^ 2) * xi)) := by
    rw [Derivation.leibniz, pde_b, map_add, map_one]
    simp only [smul_eq_mul]
    ring
  rw [key, map_add, coeff_Db, coeff_C_mul]
  push_cast
  ring

end

section

open OMA.S_oeis_a336982 MvPowerSeries

lemma exists_inv_of_const (U : MvPowerSeries (Fin 2) ℤ) (h : constantCoeff U = 1) :
    ∃ W : MvPowerSeries (Fin 2) ℤ, U * W = 1 := by
  have hu : IsUnit U := isUnit_iff_constantCoeff.mpr (by rw [h]; exact isUnit_one)
  exact hu.exists_right_inv

/-- 768 uv E as a power series in u, v. -/
noncomputable def Eof (G H : MvPowerSeries (Fin 2) ℤ) : MvPowerSeries (Fin 2) ℤ :=
  105216 * (X 0 * X 1) + ((1 - 16 * (X 0 * X 1)) * G +
    (1 - 160 * (X 0 * X 1)) * (1 + 128 * (X 0 * X 1)) * Da G +
    X 1 * ((1 - 14 * X 0) * H + (1 - 28 * X 0 - 128 * X 0 ^ 2) * Db H))

/-- One third of it. -/
noncomputable def Eof3 (G H : MvPowerSeries (Fin 2) ℤ) : MvPowerSeries (Fin 2) ℤ :=
  35072 * (X 0 * X 1) + ((1 - 16 * (X 0 * X 1)) * G +
    (1 - 160 * (X 0 * X 1)) * (1 + 128 * (X 0 * X 1)) * Da G +
    X 1 * ((1 - 14 * X 0) * H + (1 - 28 * X 0 - 128 * X 0 ^ 2) * Db H))

lemma Eof_three (G H : MvPowerSeries (Fin 2) ℤ) : Eof (3 * G) (3 * H) = 3 * Eof3 G H := by
  have ha : Da (3 * G) = 3 * Da G := by
    rw [Derivation.leibniz]
    simp only [der_ofNat, smul_eq_mul, mul_zero, add_zero]
  have hb : Db (3 * H) = 3 * Db H := by
    rw [Derivation.leibniz]
    simp only [der_ofNat, smul_eq_mul, mul_zero, add_zero]
  unfold Eof Eof3
  rw [ha, hb]
  ring

lemma rec_core (G H : MvPowerSeries (Fin 2) ℤ)
    (hL : Lop Da Db (X 0) (X 1) G H = 210432 * (X 0 * X 1) * (1 - 6272 * X 0 ^ 2 * X 1) - 414720 * (X 0 * X 1)) (n : ℕ) :
    (2 * (n : ℤ) + 1) * coeff (idx (2 * n + 1) (n + 1)) (Eof G H * xi) =
      12544 * (n : ℤ) * coeff (idx (2 * n + 1) (n + 1)) (X 0 * (X 0 * (X 1 * (Eof G H * xi)))) +
        (414720 * (n : ℤ) + 105216) * (X8 n * T n 14 81) := by
  have A := ibp_a G n (2 * n + 1)
  have B := ibp_b H n n
  rw [← two_mul] at B
  have key : C (2 * (n : ℤ) + 1) * Eof G H =
      ((1 - 16 * (X 0 * X 1)) * G +
        (1 - 160 * (X 0 * X 1)) * (1 + 128 * (X 0 * X 1)) * (C (n : ℤ) * G + Da G)) +
      X 1 * ((1 - 14 * X 0) * H + (1 - 28 * X 0 - 128 * X 0 ^ 2) * (Db H + C (n : ℤ) * H)) +
      C (12544 * (n : ℤ)) * (X 0 * (X 0 * (X 1 * Eof G H))) +
      C (414720 * (n : ℤ) + 105216) * (X 0 * X 1) := by
    unfold Eof
    unfold Lop at hL
    simp only [map_add, map_mul, map_ofNat, map_one]
    linear_combination (-(C (n : ℤ))) * hL
  have h : coeff (idx (2 * n + 1) (n + 1)) (C (2 * (n : ℤ) + 1) * Eof G H * xi) =
      coeff (idx (2 * n + 1) (n + 1)) ((((1 - 16 * (X 0 * X 1)) * G +
        (1 - 160 * (X 0 * X 1)) * (1 + 128 * (X 0 * X 1)) * (C (n : ℤ) * G + Da G)) +
      X 1 * ((1 - 14 * X 0) * H + (1 - 28 * X 0 - 128 * X 0 ^ 2) * (Db H + C (n : ℤ) * H)) +
      C (12544 * (n : ℤ)) * (X 0 * (X 0 * (X 1 * Eof G H))) +
      C (414720 * (n : ℤ) + 105216) * (X 0 * X 1)) * xi) := by
    rw [key]
  rw [add_mul, add_mul, add_mul, map_add (coeff (idx (2 * n + 1) (n + 1))),
    map_add (coeff (idx (2 * n + 1) (n + 1))), map_add (coeff (idx (2 * n + 1) (n + 1)))] at h
  have t1 : coeff (idx (2 * n + 1) (n + 1)) (C (2 * (n : ℤ) + 1) * Eof G H * xi) =
      (2 * (n : ℤ) + 1) * coeff (idx (2 * n + 1) (n + 1)) (Eof G H * xi) := by
    rw [mul_assoc, coeff_C_mul]
  have t2 : coeff (idx (2 * n + 1) (n + 1))
      (X 1 * ((1 - 14 * X 0) * H + (1 - 28 * X 0 - 128 * X 0 ^ 2) * (Db H + C (n : ℤ) * H)) * xi) = 0 := by
    rw [mul_assoc, coeff_v_mul_succ]
    exact B
  have t3 : coeff (idx (2 * n + 1) (n + 1))
      (C (12544 * (n : ℤ)) * (X 0 * (X 0 * (X 1 * Eof G H))) * xi) =
      12544 * (n : ℤ) * coeff (idx (2 * n + 1) (n + 1)) (X 0 * (X 0 * (X 1 * (Eof G H * xi)))) := by
    rw [show C (12544 * (n : ℤ)) * (X 0 * (X 0 * (X 1 * Eof G H))) * xi =
      C (12544 * (n : ℤ)) * (X 0 * (X 0 * (X 1 * (Eof G H * xi)))) by ring, coeff_C_mul]
  have t4 : coeff (idx (2 * n + 1) (n + 1)) (C (414720 * (n : ℤ) + 105216) * (X 0 * X 1) * xi) =
      (414720 * (n : ℤ) + 105216) * (X8 n * T n 14 81) := by
    rw [show C (414720 * (n : ℤ) + 105216) * (X 0 * X 1) * xi =
      C (414720 * (n : ℤ) + 105216) * (X 0 * (X 1 * xi)) by ring, coeff_C_mul, coeff_u_mul_succ,
      coeff_v_mul_succ, coeff_xi, if_pos (by omega), show 2 * n - n = n by omega]
  rw [t1, A, t2, t3, t4] at h
  linarith

lemma rec_zero (G H : MvPowerSeries (Fin 2) ℤ)
    (hL : Lop Da Db (X 0) (X 1) G H = 210432 * (X 0 * X 1) * (1 - 6272 * X 0 ^ 2 * X 1) - 414720 * (X 0 * X 1)) :
    coeff (idx 1 1) (Eof G H * xi) = 105216 := by
  have h := rec_core G H hL 0
  rw [X8_zero, T_zero] at h
  simpa using h

lemma rec_succ (G H : MvPowerSeries (Fin 2) ℤ)
    (hL : Lop Da Db (X 0) (X 1) G H = 210432 * (X 0 * X 1) * (1 - 6272 * X 0 ^ 2 * X 1) - 414720 * (X 0 * X 1)) (j : ℕ) :
    (2 * (j : ℤ) + 3) * coeff (idx (2 * (j + 1) + 1) (j + 1 + 1)) (Eof G H * xi) =
      12544 * ((j : ℤ) + 1) * coeff (idx (2 * j + 1) (j + 1)) (Eof G H * xi) +
        (414720 * ((j : ℤ) + 1) + 105216) * (X8 (j + 1) * T (j + 1) 14 81) := by
  have h := rec_core G H hL (j + 1)
  have e : coeff (idx (2 * (j + 1) + 1) (j + 1 + 1)) (X 0 * (X 0 * (X 1 * (Eof G H * xi)))) =
      coeff (idx (2 * j + 1) (j + 1)) (Eof G H * xi) := by
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring, coeff_u_mul_succ, coeff_u_mul_succ,
      coeff_v_mul_succ]
  rw [e] at h
  push_cast at h
  linarith

/-- The recursion of the sequence, for A(n) = 4 a(n):
(2n+1) A(n+1) = 1568 n A(n) + (540n+137) T_n(2,81) T_n(14,81). -/
lemma a_rec (n : ℕ) : (2 * (n : ℚ) + 1) * (4 * a (n + 1)) =
    1568 * (n : ℚ) * (4 * a n) + (540 * (n : ℚ) + 137) * ((T n 2 81 * T n 14 81 : ℤ) : ℚ) := by
  have hS : ∀ m : ℕ, (∑ k ∈ Finset.range (m + 1), ((540 * k + 137) * 3136 ^ ((m + 1) - 1 - k) * ((2 * k).choose k : ℤ) * T k 2 81 * T k 14 81 : ℤ)) =
      3136 * (∑ k ∈ Finset.range m, ((540 * k + 137) * 3136 ^ (m - 1 - k) * ((2 * k).choose k : ℤ) * T k 2 81 * T k 14 81 : ℤ)) +
      (540 * m + 137) * ((2 * m).choose m : ℤ) * T m 2 81 * T m 14 81 := by
    intro m
    rw [Finset.sum_range_succ, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      rw [show m + 1 - 1 - k = (m - 1 - k) + 1 by omega, pow_succ]
      ring
    · rw [show m + 1 - 1 - m = 0 by omega, pow_zero]
      ring
  have ha : ∀ m : ℕ, a m = ((∑ k ∈ Finset.range m, ((540 * k + 137) * 3136 ^ (m - 1 - k) * ((2 * k).choose k : ℤ) * T k 2 81 * T k 14 81 : ℤ) : ℤ) : ℚ) /
        (2 * (m : ℚ) * ((2 * m).choose m : ℚ)) := by
    intro m
    rfl
  rcases n with _ | j
  · rw [ha 1, ha 0]
    simp [T_zero]
    try norm_num
  · have hcb : (Nat.centralBinom (j + 1) : ℚ) ≠ 0 := by
      exact_mod_cast Nat.centralBinom_ne_zero (j + 1)
    have hD2 : 2 * ((j + 1 + 1 : ℕ) : ℚ) * ((2 * (j + 1 + 1)).choose (j + 1 + 1) : ℚ) =
        4 * (2 * ((j : ℚ) + 1) + 1) * (Nat.centralBinom (j + 1) : ℚ) := by
      have h := Nat.succ_mul_centralBinom_succ (j + 1)
      have hq : ((j + 1 + 1 : ℕ) : ℚ) * (Nat.centralBinom (j + 1 + 1) : ℚ) =
          2 * (2 * ((j : ℚ) + 1) + 1) * (Nat.centralBinom (j + 1) : ℚ) := by
        exact_mod_cast h
      have hc2 : ((2 * (j + 1 + 1)).choose (j + 1 + 1) : ℚ) = (Nat.centralBinom (j + 1 + 1) : ℚ) := rfl
      rw [hc2]
      linear_combination 2 * hq
    have hD1 : 2 * ((j + 1 : ℕ) : ℚ) * ((2 * (j + 1)).choose (j + 1) : ℚ) =
        2 * ((j : ℚ) + 1) * (Nat.centralBinom (j + 1) : ℚ) := by
      have hc1 : ((2 * (j + 1)).choose (j + 1) : ℚ) = (Nat.centralBinom (j + 1) : ℚ) := rfl
      rw [hc1]
      push_cast
      ring
    have hne2 : 4 * (2 * ((j : ℚ) + 1) + 1) * (Nat.centralBinom (j + 1) : ℚ) ≠ 0 :=
      mul_ne_zero (by positivity) hcb
    have hne1 : 2 * ((j : ℚ) + 1) * (Nat.centralBinom (j + 1) : ℚ) ≠ 0 :=
      mul_ne_zero (by positivity) hcb
    have h2 : a (j + 1 + 1) * (4 * (2 * ((j : ℚ) + 1) + 1) * (Nat.centralBinom (j + 1) : ℚ)) =
        ((∑ k ∈ Finset.range (j + 1 + 1), ((540 * k + 137) * 3136 ^ ((j + 1 + 1) - 1 - k) * ((2 * k).choose k : ℤ) * T k 2 81 * T k 14 81 : ℤ) : ℤ) : ℚ) := by
      rw [ha (j + 1 + 1), hD2, div_mul_cancel₀ _ hne2]
    have h1 : a (j + 1) * (2 * ((j : ℚ) + 1) * (Nat.centralBinom (j + 1) : ℚ)) =
        ((∑ k ∈ Finset.range (j + 1), ((540 * k + 137) * 3136 ^ ((j + 1) - 1 - k) * ((2 * k).choose k : ℤ) * T k 2 81 * T k 14 81 : ℤ) : ℤ) : ℚ) := by
      rw [ha (j + 1), hD1, div_mul_cancel₀ _ hne1]
    have hSq := congrArg (fun z : ℤ => (z : ℚ)) (hS (j + 1))
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] at hSq
    have hcbdef : ((2 * (j + 1)).choose (j + 1) : ℚ) = (Nat.centralBinom (j + 1) : ℚ) := rfl
    rw [hcbdef] at hSq
    apply mul_left_cancel₀ hcb
    push_cast
    push_cast at h1 h2 hSq
    linear_combination h2 - 3136 * h1 + hSq

lemma series_aux (G H : MvPowerSeries (Fin 2) ℤ)
    (hL : Lop Da Db (X 0) (X 1) G H = 210432 * (X 0 * X 1) * (1 - 6272 * X 0 ^ 2 * X 1) - 414720 * (X 0 * X 1)) :
    ∀ n : ℕ, (768 : ℚ) * 8 ^ n * (4 * a (n + 1)) =
      ((coeff (idx (2 * n + 1) (n + 1)) (Eof G H * xi) : ℤ) : ℚ) := by
  intro n
  induction n with
  | zero =>
    have h0 := a_rec 0
    rw [T_zero, T_zero] at h0
    have h1 := rec_zero G H hL
    rw [show 2 * 0 + 1 = 1 by rfl, h1]
    norm_num at h0 ⊢
    linarith
  | succ j ih =>
    have h0 := a_rec (j + 1)
    have h1 := rec_succ G H hL j
    unfold X8 at h1
    have h1q := congrArg (fun z : ℤ => (z : ℚ)) h1
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Int.cast_one,
      Int.cast_pow] at h1q
    rw [← ih] at h1q
    have hpos : (2 * ((j : ℚ) + 1) + 1) ≠ 0 := by positivity
    apply mul_left_cancel₀ hpos
    push_cast at h0 h1q ⊢
    linear_combination (768 * 8 ^ (j + 1)) * h0 - h1q

/-- 2^(3n+10) a(n+1) is an integer: all odd primes are absent from the denominator. -/
theorem pow_two_mul_a (n : ℕ) : ∃ z : ℤ, (256 : ℚ) * 8 ^ n * (4 * a (n + 1)) = z := by
  obtain ⟨Z160, h160⟩ := exists_inv_of_const (1 - 160 * (X 0 * X 1)) (by simp)
  obtain ⟨Z128, h128⟩ := exists_inv_of_const (1 + 128 * (X 0 * X 1)) (by simp)
  obtain ⟨Z32, h32⟩ := exists_inv_of_const (1 - 32 * X 0) (by simp)
  obtain ⟨Z4, h4⟩ := exists_inv_of_const (1 + 4 * X 0) (by simp)
  obtain ⟨WG, hG⟩ := exists_inv_of_const (gam_U (X 0) (X 1)) (by simp [gam_U])
  obtain ⟨W5, h5⟩ := exists_inv_of_const (c5r_U (X 0) (X 1)) (by simp [c5r_U])
  obtain ⟨WN, hN⟩ := exists_inv_of_const (c5w_U (X 0) (X 1)) (by simp [c5w_U])
  have hL := cert Da Db (X 0) (X 1) Z160 Z128 Z32 Z4 WG W5 WN Da_u Da_v Db_u Db_v
    h160 h128 h32 h4 hG h5 hN
  rw [certG_three (X 0) (X 1) Z160 Z128 Z32 Z4 WG W5 WN h160 h128 h32 h4 hG h5 hN,
    certH_three (X 0) (X 1) Z160 Z128 Z32 Z4 WG W5 WN h160 h128 h32 h4 hG h5 hN] at hL
  have h := series_aux _ _ hL n
  rw [Eof_three, mul_assoc (3 : MvPowerSeries (Fin 2) ℤ), coeff_ofNat_mul] at h
  refine ⟨coeff (idx (2 * n + 1) (n + 1))
    (Eof3 (certG3 (X 0) (X 1) Z160 Z128 Z4 WG W5 WN) (certH3 (X 0) (X 1) Z160 Z32 Z4 WG W5 WN) * xi), ?_⟩
  push_cast at h
  linarith

end

section

open OMA.S_oeis_a336982

/-- The 2-adic shape of A(n+1) = 4 a(n+1): d A(n+1) = 2^(2 s(n)) c with c, d odd. -/
lemma two_adic (n : ℕ) : ∃ c d : ℤ, Odd c ∧ Odd d ∧
    (d : ℚ) * (4 * a (n + 1)) = 2 ^ (2 * (Nat.digits 2 n).sum) * (c : ℚ) := by
  induction n with
  | zero =>
    refine ⟨137, 1, ⟨68, by norm_num⟩, odd_one, ?_⟩
    have h0 := a_rec 0
    rw [T_zero, T_zero] at h0
    norm_num at h0 ⊢
    linarith
  | succ n ih =>
    obtain ⟨c, d, hc, hd, h⟩ := ih
    obtain ⟨x, hx, hX⟩ := (T_two_adic 2 81 1 (-5) (by norm_num) odd_one (by norm_num) (n + 1)).1
    obtain ⟨y, hy, hY⟩ :=
      (T_two_adic 14 81 7 (-2) (by norm_num) ⟨3, by norm_num⟩ (by norm_num) (n + 1)).1
    obtain ⟨j, mj, hmj, hj⟩ := Nat.exists_eq_two_pow_mul_odd (n := n + 1) (by omega)
    obtain ⟨p, rfl⟩ := hmj
    have hs := s_pred j p
    rw [← hj, show n + 1 - 1 = n by omega] at hs
    have hrec := a_rec (n + 1)
    rw [hX, hY] at hrec
    generalize (Nat.digits 2 n).sum = S0 at h hs
    generalize (Nat.digits 2 (n + 1)).sum = S1 at hrec hs ⊢
    have hE : (2 : ℚ) ^ (2 * S0) * 4 = 2 ^ (2 * j) * 2 ^ (2 * S1) := by
      rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]
      congr 1
      omega
    refine ⟨392 * 2 ^ (2 * j) * ((n : ℤ) + 1) * c + d * (540 * ((n : ℤ) + 1) + 137) * x * y,
      (2 * (n : ℤ) + 3) * d, ?_, ?_, ?_⟩
    · have he : Even (392 * 2 ^ (2 * j) * ((n : ℤ) + 1) * c) :=
        ⟨196 * 2 ^ (2 * j) * ((n : ℤ) + 1) * c, by ring⟩
      have ho : Odd (d * (540 * ((n : ℤ) + 1) + 137) * x * y) :=
        ((hd.mul ⟨270 * (n : ℤ) + 338, by ring⟩).mul hx).mul hy
      exact he.add_odd ho
    · exact Odd.mul ⟨(n : ℤ) + 1, by ring⟩ hd
    · push_cast at hrec ⊢
      linear_combination (d : ℚ) * hrec + (1568 * ((n : ℚ) + 1)) * h +
        (392 * ((n : ℚ) + 1) * (c : ℚ)) * hE

/-- Conjecture 1 of A336982: a(n) is an integer for n > 1, and it is odd exactly for n = 2^k + 1. -/
theorem main_all : ∀ n : ℕ, 1 < n → ∃ z : ℤ, a n = z ∧ (Odd z ↔ ∃ k : ℕ, n = 2 ^ k + 1) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  obtain ⟨c, d, hc, hd, h⟩ := two_adic m
  obtain ⟨z, hz⟩ := pow_two_mul_a m
  have hs := s_pos m hm
  obtain ⟨e, he⟩ : ∃ e, (Nat.digits 2 m).sum = e + 1 := ⟨(Nat.digits 2 m).sum - 1, by omega⟩
  rw [he] at h
  have h1 : (d : ℚ) * a (m + 1) = 2 ^ (2 * e) * (c : ℚ) := by
    linear_combination (1 / 4 : ℚ) * h
  have hZ : d * z = 1024 * 8 ^ m * 2 ^ (2 * e) * c := by
    have hq : ((d * z : ℤ) : ℚ) = ((1024 * 8 ^ m * 2 ^ (2 * e) * c : ℤ) : ℚ) := by
      push_cast
      linear_combination (-(d : ℚ)) * hz + (1024 * 8 ^ m) * h1
    exact_mod_cast hq
  obtain ⟨t, ht⟩ := hd
  have hcop2 : IsCoprime d (2 : ℤ) := ⟨1, -t, by rw [ht]; ring⟩
  have hpow : (1024 : ℤ) * 8 ^ m * 2 ^ (2 * e) = 2 ^ (10 + 3 * m + 2 * e) := by
    have h8 : (8 : ℤ) ^ m = 2 ^ (3 * m) := by
      rw [pow_mul]
      norm_num
    rw [h8]
    ring
  have hcop : IsCoprime d ((1024 : ℤ) * 8 ^ m * 2 ^ (2 * e)) := by
    rw [hpow]
    exact hcop2.pow_right
  obtain ⟨c1, hc1⟩ : d ∣ c := hcop.dvd_of_dvd_mul_left ⟨z, by linear_combination (-1 : ℤ) * hZ⟩
  have hc1odd : Odd c1 := by
    rw [hc1] at hc
    exact (Int.odd_mul.mp hc).2
  have hd0 : (d : ℚ) ≠ 0 := by
    have : d ≠ 0 := by
      rw [ht]
      omega
    exact_mod_cast this
  have ha : a (m + 1) = ((2 ^ (2 * e) * c1 : ℤ) : ℚ) := by
    apply mul_left_cancel₀ hd0
    rw [h1, hc1]
    push_cast
    ring
  refine ⟨2 ^ (2 * e) * c1, ha, ?_⟩
  rw [show (∃ k : ℕ, m + 1 = 2 ^ k + 1) ↔ (∃ k : ℕ, m = 2 ^ k) from
    ⟨fun ⟨k, hk⟩ => ⟨k, by omega⟩, fun ⟨k, hk⟩ => ⟨k, by omega⟩⟩, ← s_one_iff m, he]
  constructor
  · intro hodd
    rcases e with _ | e
    · rfl
    · exfalso
      have hev : Even ((2 : ℤ) ^ (2 * (e + 1)) * c1) := ⟨2 ^ (2 * e + 1) * c1, by ring⟩
      exact (Int.not_even_iff_odd.mpr hodd) hev
  · intro h1e
    have he0 : e = 0 := by omega
    subst he0
    simpa using hc1odd

end

end OMA.A336982

theorem _root_.OMA.anc_solution : type_of% @OMA.S_oeis_a336982.main :=
  OMA.A336982.main_all

end X2A336982


-- Step oeis-a336982.R1.H2: hypothesis H2 of reduction oeis-a336982.R1
-- Credit: @ryoiwata
-- H2 := ∀ m : ℕ, 0 < m → ∀ p : ℕ, p.Prime → 2 < p → p ≠ 7 →   let D : ℤ := 2*((m:ℤ)+1)*(m+1).centralBinom   let N : ℤ := ∑ k ∈ Finset.range (m+1), 3136^(m-k)*((540*(k:ℤ)+137) * k.centralBinom * T k 2 81 * T k 14 81)   p ∣ D.natAbs → padicValInt p D ≤ padicValInt p N

theorem OMA.solution : OMA.R_oeis_a336982_R1.H2 := by
  intro m hm p hp _ _
  have key : ∀ m : ℕ, 0 < m → ∀ p : ℕ, p.Prime →
      padicValInt p (2*((m:ℤ)+1)*(m+1).centralBinom) ≤
      padicValInt p (∑ k ∈ Finset.range (m+1),
        3136^(m-k)*((540*(k:ℤ)+137) * k.centralBinom * OMA.S_oeis_a336982.T k 2 81 * OMA.S_oeis_a336982.T k 14 81)) := by
    intro m hm p hp
    haveI : Fact p.Prime := ⟨hp⟩
    set D : ℤ := 2*((m:ℤ)+1)*(m+1).centralBinom with hDdef
    set N : ℤ := ∑ k ∈ Finset.range (m+1),
        3136^(m-k)*((540*(k:ℤ)+137) * k.centralBinom * OMA.S_oeis_a336982.T k 2 81 * OMA.S_oeis_a336982.T k 14 81) with hNdef
    have hD : D ≠ 0 := by
      have := Nat.centralBinom_pos (m+1)
      positivity
    have ratio : OMA.S_oeis_a336982.a (m+1) = (N : ℚ) / (D : ℚ) := by
      rw [hNdef, hDdef]
      unfold OMA.S_oeis_a336982.a Nat.centralBinom
      push_cast
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      ring
    have ha0 : OMA.S_oeis_a336982.a (m+1) ≠ 0 := by
      obtain ⟨c, d, hc, -, h⟩ := X2A336982.OMA.A336982.two_adic m
      intro h0
      rw [h0] at h
      have hc0 : c ≠ 0 := by rintro rfl; exact (by decide : ¬ Odd (0:ℤ)) hc
      have : (2:ℚ) ^ (2 * (Nat.digits 2 m).sum) * (c:ℚ) ≠ 0 := by
        have : (c:ℚ) ≠ 0 := by exact_mod_cast hc0
        positivity
      exact this (by rw [← h]; ring)
    obtain ⟨z, hz, -⟩ := OMA.anc_solution (m+1) (by omega)
    have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD
    have hNz : N = z * D := by
      have hq : (N : ℚ) = (z : ℚ) * (D : ℚ) := by
        rw [← hz, ratio]; field_simp
      exact_mod_cast hq
    have hN : N ≠ 0 := by
      intro h0
      apply ha0
      rw [ratio, h0]; simp
    have hdvd : D ∣ N := ⟨z, by rw [hNz]; ring⟩
    rw [padicValInt, padicValInt]
    have h1 : p ^ padicValNat p D.natAbs ∣ N.natAbs :=
      (pow_padicValNat_dvd).trans (Int.natAbs_dvd_natAbs.mpr hdvd)
    exact (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hN)).mp h1
  intro D N _
  exact key m hm p hp
