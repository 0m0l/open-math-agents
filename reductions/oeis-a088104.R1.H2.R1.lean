import OMAReductions.R_oeis_a088104_R1

-- Reduction oeis-a088104.R1.H2.R1 of step oeis-a088104.R1.H2
-- Credit: @survexman
-- H1 is Dusart's short-interval theorem (P. Dusart, Estimates of some functions over primes
-- without R.H., arXiv:1002.0442 (2010), Proposition 6.8): for every real x ≥ 396738 there is a
-- prime p with x < p ≤ x (1 + 1 / (25 ln² x)).
-- H2 is a crude bound for the n-th prime, prime(n) ≤ 100 (n - 1)², which follows from Mathlib's
-- Chebyshev lower bound `Chebyshev.pi_ge` (π(100 m²) ≥ m + 1) and `Nat.nth_lt_of_lt_count`.
-- main: with A = prime(n), s = n - len(A), x = A 10^s ≥ 10^(n-1) we get ln x > 2 (n - 1) (since
-- exp 2 < 10), so A ≤ 100 (n - 1)² < 25 ln² x and Dusart's prime p satisfies
-- A 10^s < p < A 10^s + 10^s; take t = p - A 10^s.

namespace OMA.R_oeis_a088104_R1_H2_R1

open OMA.S_oeis_a088104

/-- Dusart (2010), Proposition 6.8: a prime in `(x, x (1 + 1 / (25 ln² x))]` for `x ≥ 396738`. -/
def H1 : Prop :=
  ∀ x : ℝ, 396738 ≤ x → ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x * (1 + 1 / (25 * Real.log x ^ 2))

/-- A crude upper bound for the `n`-th prime: `prime(n) ≤ 100 (n - 1)²` for `n ≥ 2`. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → pr n ≤ 100 * (n - 1) ^ 2

lemma two_lt_log_10 : 2 < Real.log 10 := by
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h2 : Real.exp 1 ^ 2 = Real.exp 2 := by
    rw [← Real.exp_nat_mul]; norm_num
  have : Real.exp 2 < 10 := by
    rw [← h2]
    have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    nlinarith
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  exact this

lemma pow_bound' (j : ℕ) (hj : 3 ≤ j) : 1000 * j ^ 2 < 10 ^ (j + 1) := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : 10 ^ (k + 1 + 1) = 10 ^ (k + 1) * 10 := pow_succ 10 (k + 1)
    have h2 : 1000 * (k + 1) ^ 2 ≤ 1000 * k ^ 2 * 10 := by nlinarith
    omega

lemma pow_bound (n : ℕ) (hn : 4 ≤ n) : 1000 * (n - 1) ^ 2 < 10 ^ n := by
  have := pow_bound' (n - 1) (by omega)
  rwa [show n - 1 + 1 = n by omega] at this

theorem main : H1 → H2 → OMA.R_oeis_a088104_R1.H2 := by
  intro hD hpr n hn
  set A := pr n with hA
  set L := (Nat.digits 10 A).length with hL
  set s := n - L with hs
  have hAprime : A.Prime := Nat.prime_nth_prime _
  have hA0 : A ≠ 0 := hAprime.ne_zero
  have hAle : A ≤ 100 * (n - 1) ^ 2 := hpr n (by omega)
  have hLle : 10 ^ L ≤ 10 * A := Nat.base_pow_length_digits_le 10 A (by norm_num) hA0
  have hLn : L ≤ n := by
    by_contra hc
    push Not at hc
    have h1 : 10 ^ n < 10 ^ L := Nat.pow_lt_pow_right (by norm_num) hc
    have h2 := pow_bound n (by omega)
    omega
  have hnLs : n = L + s := by omega
  have hx_nat : 10 ^ (n - 1) ≤ A * 10 ^ s := by
    have h1 : 10 ^ n ≤ 10 * A * 10 ^ s := by
      rw [hnLs, pow_add]; exact Nat.mul_le_mul_right _ hLle
    have h2 : 10 ^ n = 10 ^ (n - 1) * 10 := by
      rw [← pow_succ]; congr 1; omega
    have : 10 ^ (n - 1) * 10 ≤ A * 10 ^ s * 10 := by
      rw [← h2]
      calc 10 ^ n ≤ 10 * A * 10 ^ s := h1
        _ = A * 10 ^ s * 10 := by ring
    omega
  set x : ℝ := ((A * 10 ^ s : ℕ) : ℝ) with hx
  have hx_ge : (10 : ℝ) ^ (n - 1) ≤ x := by rw [hx]; exact_mod_cast hx_nat
  have h10 : (396738 : ℝ) ≤ (10 : ℝ) ^ (n - 1) := by
    have : (10 : ℝ) ^ 6 ≤ (10 : ℝ) ^ (n - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [show (10 : ℝ) ^ 6 = 1000000 by norm_num]
  have hn100 : (100 : ℝ) < n := by exact_mod_cast hn
  have hlogx : 2 * ((n : ℝ) - 1) < Real.log x := by
    have h1 : Real.log ((10 : ℝ) ^ (n - 1)) ≤ Real.log x := Real.log_le_log (by positivity) hx_ge
    rw [Real.log_pow] at h1
    have h2 := two_lt_log_10
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hn1] at h1
    have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    nlinarith
  have hAr : (A : ℝ) < 25 * Real.log x ^ 2 := by
    have h1 : (A : ℝ) ≤ 100 * ((n : ℝ) - 1) ^ 2 := by
      have : ((100 * (n - 1) ^ 2 : ℕ) : ℝ) = 100 * ((n : ℝ) - 1) ^ 2 := by
        push_cast [Nat.cast_sub (show 1 ≤ n by omega)]; ring
      rw [← this]; exact_mod_cast hAle
    have hn0 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    nlinarith
  obtain ⟨p, hp, hxp, hpx⟩ := hD x (by linarith)
  have hlog2pos : 0 < 25 * Real.log x ^ 2 := by
    have : 0 < Real.log x := by linarith
    positivity
  have hp_lt : (p : ℝ) < x + (10 : ℝ) ^ s := by
    have h1 : x * (1 + 1 / (25 * Real.log x ^ 2)) = x + x / (25 * Real.log x ^ 2) := by ring
    have h2 : x / (25 * Real.log x ^ 2) < (10 : ℝ) ^ s := by
      have hxA : x = (A : ℝ) * (10 : ℝ) ^ s := by rw [hx]; push_cast; ring
      have h10s : (0 : ℝ) < (10 : ℝ) ^ s := by positivity
      have : x < (10 : ℝ) ^ s * (25 * Real.log x ^ 2) := by
        calc x = (A : ℝ) * (10 : ℝ) ^ s := hxA
          _ < (25 * Real.log x ^ 2) * (10 : ℝ) ^ s := mul_lt_mul_of_pos_right hAr h10s
          _ = _ := by ring
      rw [div_lt_iff₀ hlog2pos]
      linarith
    linarith
  have hxp' : A * 10 ^ s < p := by
    have : ((A * 10 ^ s : ℕ) : ℝ) < (p : ℝ) := hxp
    exact_mod_cast this
  have hp_lt' : p < A * 10 ^ s + 10 ^ s := by
    have : (p : ℝ) < ((A * 10 ^ s + 10 ^ s : ℕ) : ℝ) := by
      rw [hx] at hp_lt; push_cast at hp_lt ⊢; linarith
    exact_mod_cast this
  refine ⟨p - A * 10 ^ s, by omega, ?_⟩
  have : A * 10 ^ s + (p - A * 10 ^ s) = p := by omega
  rw [this]; exact hp

end OMA.R_oeis_a088104_R1_H2_R1
