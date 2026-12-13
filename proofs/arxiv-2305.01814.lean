import OMAStatements.S_arxiv_2305_01814

open OMA.S_arxiv_2305_01814
open MvPolynomial
open scoped BigOperators

private lemma pderiv_X_pow_self (a : Bool) :
    ∀ n : ℕ, 1 ≤ n → pderiv a (X a ^ n : P) = C (n : ℝ) * X a ^ (n - 1) := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [pow_succ, pderiv_mul, ih (by omega), pderiv_X_self]
      simp only [Nat.add_sub_cancel]
      push_cast
      rw [mul_assoc, ← pow_succ]
      simp only [map_add, map_one]
      ring

private lemma pderiv_X_pow_ne {a b : Bool} (hab : a ≠ b) :
    ∀ n : ℕ, pderiv a (X b ^ n : P) = 0 := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pderiv_mul, ih, pderiv_X_of_ne hab.symm]
    simp

private lemma poisson_add (H u v : P) :
    poisson H (u + v) = poisson H u + poisson H v := by
  simp only [poisson, map_add]
  ring

private lemma poisson_C_mul (H : P) (c : ℝ) (u : P) :
    poisson H (C c * u) = C c * poisson H u := by
  simp only [poisson, pderiv_C_mul]
  ring

private lemma main_gen (s : ℝ) (k : ℕ) (hk : 2 ≤ k) :
    ∀ (j i : ℕ),
      poisson (ξ ^ 2 + C s * x ^ k) (reductionPolynomial s k j i) =
        x ^ i * ξ ^ (2 * j) -
          C (∏ p ∈ Finset.range j, reductionFactor s k (i + p * k) (j - 1 - p)) *
            x ^ (i + k * j) := by
  intro j
  induction j with
  | zero =>
    intro i
    simp [reductionPolynomial, poisson]
  | succ j ih =>
    intro i
    rw [reductionPolynomial, poisson_add, poisson_C_mul, poisson_C_mul, ih (i + k)]
    have hH1 : pderiv true (ξ ^ 2 + C s * x ^ k) = C 2 * ξ := by
      dsimp only [x, ξ]
      rw [map_add, pderiv_X_pow_self true 2 (by omega), pderiv_C_mul,
        pderiv_X_pow_ne (by decide : (true : Bool) ≠ false) k]
      simp
    have hH2 : pderiv false (ξ ^ 2 + C s * x ^ k) = C s * (C (k : ℝ) * x ^ (k - 1)) := by
      dsimp only [x, ξ]
      rw [map_add, pderiv_X_pow_ne (by decide : (false : Bool) ≠ true) 2, pderiv_C_mul,
        pderiv_X_pow_self false k (by omega)]
      simp
    have hu1 : pderiv false (x ^ (i + 1) * ξ ^ (2 * j + 1)) =
        C ((i : ℝ) + 1) * x ^ i * ξ ^ (2 * j + 1) := by
      dsimp only [x, ξ]
      rw [pderiv_mul, pderiv_X_pow_self false (i + 1) (by omega),
        pderiv_X_pow_ne (by decide : (false : Bool) ≠ true) (2 * j + 1)]
      push_cast
      simp
    have hu2 : pderiv true (x ^ (i + 1) * ξ ^ (2 * j + 1)) =
        x ^ (i + 1) * (C (2 * (j : ℝ) + 1) * ξ ^ (2 * j)) := by
      dsimp only [x, ξ]
      rw [pderiv_mul, pderiv_X_pow_ne (by decide : (true : Bool) ≠ false) (i + 1),
        pderiv_X_pow_self true (2 * j + 1) (by omega)]
      push_cast
      simp
    have hterm1 : poisson (ξ ^ 2 + C s * x ^ k) (x ^ (i + 1) * ξ ^ (2 * j + 1)) =
        C (2 * ((i : ℝ) + 1)) * (x ^ i * ξ ^ (2 * (j + 1))) -
          C (s * (2 * (j : ℝ) + 1) * k) * (x ^ (i + k) * ξ ^ (2 * j)) := by
      rw [poisson, hH1, hH2, hu1, hu2]
      have hk1 : k - 1 + (i + 1) = i + k := by omega
      have hj2 : 1 + (2 * j + 1) = 2 * (j + 1) := by omega
      calc
        C 2 * ξ * (C ((i : ℝ) + 1) * x ^ i * ξ ^ (2 * j + 1)) -
            C s * (C (k : ℝ) * x ^ (k - 1)) * (x ^ (i + 1) * (C (2 * (j : ℝ) + 1) * ξ ^ (2 * j)))
          = C (2 * ((i : ℝ) + 1)) * (x ^ i * (ξ ^ 1 * ξ ^ (2 * j + 1))) -
              C (s * (2 * (j : ℝ) + 1) * k) * (x ^ (k - 1) * x ^ (i + 1) * ξ ^ (2 * j)) := by
            simp only [map_mul, pow_one]
            ring
        _ = C (2 * ((i : ℝ) + 1)) * (x ^ i * ξ ^ (2 * (j + 1))) -
              C (s * (2 * (j : ℝ) + 1) * k) * (x ^ (i + k) * ξ ^ (2 * j)) := by
            rw [← pow_add, ← pow_add, hk1, hj2]
    rw [hterm1]
    have hne : (2 * ((i : ℝ) + 1)) ≠ 0 := by positivity
    have hcoeff1 : C ((2 * ((i : ℝ) + 1))⁻¹) * C (2 * ((i : ℝ) + 1)) = (1 : P) := by
      rw [← map_mul, inv_mul_cancel₀ hne, map_one]
    have hcoeff2 : (C ((2 * ((i : ℝ) + 1))⁻¹) : P) * C (s * (2 * (j : ℝ) + 1) * k) =
        C (reductionFactor s k i j) := by
      rw [← map_mul]
      congr 1
      simp only [reductionFactor]
      ring
    have hpow : x ^ (i + k + k * j) = x ^ (i + k * (j + 1)) := by
      congr 1
      ring
    have hprod : ∏ p ∈ Finset.range (j + 1), reductionFactor s k (i + p * k) (j + 1 - 1 - p) =
        reductionFactor s k i j *
          ∏ p ∈ Finset.range j, reductionFactor s k (i + k + p * k) (j - 1 - p) := by
      rw [Finset.prod_range_succ']
      simp only [Nat.zero_mul, Nat.add_zero, Nat.add_sub_cancel, Nat.sub_zero]
      rw [mul_comm]
      congr 1
      refine Finset.prod_congr rfl ?_
      intro p _
      have ha : i + (p + 1) * k = i + k + p * k := by ring
      have hb : j - (p + 1) = j - 1 - p := by omega
      rw [ha, hb]
    rw [mul_sub, ← mul_assoc, hcoeff1, one_mul, ← mul_assoc, hcoeff2, mul_sub]
    rw [hprod, map_mul, ← hpow]
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_01814.main := by
  intro s k i j _ hk _
  exact main_gen s k hk j i
