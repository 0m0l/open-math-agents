import OMAReductions.R_OeisA245212_conjecture_R1_H1_R2_H3_R1

namespace OMA.Sol_OeisA245212_H1

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
open OMA.R_OeisA245212_conjecture_R1_H1_R2_H3_R1 (moment_prime_pow M_mul)

/-- Truncated geometric sums are submultiplicative: `S (m + n) ≤ S m * S n`. -/
lemma geom_le_mul (x : ℝ) (hx : 0 ≤ x) (m n : ℕ) :
    ∑ i ∈ range (m + n + 1), x ^ i ≤
      (∑ i ∈ range (m + 1), x ^ i) * ∑ i ∈ range (n + 1), x ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show m + (n + 1) + 1 = (m + n + 1) + 1 by ring, sum_range_succ,
      sum_range_succ (fun i => x ^ i) (n + 1), mul_add]
    have h1 : x ^ m ≤ ∑ i ∈ range (m + 1), x ^ i :=
      single_le_sum (f := fun i => x ^ i) (fun i _ => pow_nonneg hx i) (self_mem_range_succ m)
    have h2 : x ^ (m + n + 1) = x ^ m * x ^ (n + 1) := by rw [← pow_add]; ring_nf
    rw [h2]
    have := mul_le_mul_of_nonneg_right h1 (pow_nonneg hx (n + 1))
    linarith

/-- `∑_{j ≤ e} (j+1) x^j = ∑_{k ≤ e} x^k S (e - k)`. -/
lemma moment_split (x : ℝ) (e : ℕ) :
    ∑ j ∈ range (e + 1), x ^ j * ((j : ℝ) + 1) =
      ∑ k ∈ range (e + 1), x ^ k * ∑ i ∈ range (e - k + 1), x ^ i := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun k => x ^ k * ∑ i ∈ range (e + 1 - k + 1), x ^ i)]
    have hstep : ∀ k ∈ range (e + 1), x ^ k * ∑ i ∈ range (e + 1 - k + 1), x ^ i =
        x ^ k * ∑ i ∈ range (e - k + 1), x ^ i + x ^ (e + 1) := by
      intro k hk
      rw [mem_range] at hk
      rw [show e + 1 - k + 1 = (e - k + 1) + 1 by omega, sum_range_succ, mul_add, ← pow_add]
      congr 2
      omega
    rw [sum_congr rfl hstep, sum_add_distrib]
    simp
    ring

/-- The local inequality `(e+1)^2 x^e S e ≤ (∑_{j ≤ e} (j+1) x^j)^2` for `x ≥ 0`. -/
lemma local_ineq (x : ℝ) (hx : 0 ≤ x) (e : ℕ) :
    ((e : ℝ) + 1) ^ 2 * (x ^ e * ∑ i ∈ range (e + 1), x ^ i) ≤
      (∑ j ∈ range (e + 1), x ^ j * ((j : ℝ) + 1)) ^ 2 := by
  set S : ℕ → ℝ := fun n => ∑ i ∈ range (n + 1), x ^ i with hS
  have hS0 : ∀ n, 0 ≤ S n := fun n => sum_nonneg fun i _ => pow_nonneg hx i
  set Q : ℝ := x ^ e * S e with hQdef
  have hQ : 0 ≤ Q := mul_nonneg (pow_nonneg hx e) (hS0 e)
  set a : ℕ → ℝ := fun k => x ^ k * S (e - k) with ha
  have ha0 : ∀ k, 0 ≤ a k := fun k => mul_nonneg (pow_nonneg hx k) (hS0 _)
  have hM : ∑ j ∈ range (e + 1), x ^ j * ((j : ℝ) + 1) = ∑ k ∈ range (e + 1), a k :=
    moment_split x e
  have hrefl : ∑ k ∈ range (e + 1), a (e - k) = ∑ k ∈ range (e + 1), a k := by
    have := sum_range_reflect a (e + 1)
    simpa using this
  have hpair : ∀ k ∈ range (e + 1), Q ≤ a k * a (e - k) := by
    intro k hk
    rw [mem_range] at hk
    have hk' : e - (e - k) = k := by omega
    have hg := geom_le_mul x hx k (e - k)
    rw [show k + (e - k) + 1 = e + 1 by omega] at hg
    simp only [ha, hk']
    have hxe : x ^ e = x ^ k * x ^ (e - k) := by rw [← pow_add]; congr 1; omega
    calc Q = x ^ e * S e := rfl
      _ ≤ x ^ e * (S k * S (e - k)) := mul_le_mul_of_nonneg_left hg (pow_nonneg hx e)
      _ = x ^ k * S (e - k) * (x ^ (e - k) * S k) := by rw [hxe]; ring
  have hsq : ∀ k ∈ range (e + 1), 2 * Real.sqrt Q ≤ a k + a (e - k) := by
    intro k hk
    have h1 := hpair k hk
    have hs := Real.sq_sqrt hQ
    have hs0 := Real.sqrt_nonneg Q
    have hak := ha0 k
    have hbk := ha0 (e - k)
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [sq_nonneg (a k - a (e - k))]
  have hsum := sum_le_sum hsq
  rw [sum_add_distrib, hrefl, sum_const, card_range, nsmul_eq_mul] at hsum
  have hMge : ((e : ℝ) + 1) * Real.sqrt Q ≤ ∑ k ∈ range (e + 1), a k := by
    push_cast at hsum
    linarith
  rw [hM]
  have h0 : 0 ≤ ((e : ℝ) + 1) * Real.sqrt Q := by positivity
  have := pow_le_pow_left₀ h0 hMge 2
  rw [mul_pow, Real.sq_sqrt hQ] at this
  exact this

/-- The prime-power case of the main inequality. -/
lemma key_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    σ 1 (p ^ e) * (p ^ e * (p ^ e).divisors.card ^ 2) ≤
      (∑ d ∈ (p ^ e).divisors, d * d.divisors.card) ^ 2 := by
  rw [moment_prime_pow hp, sigma_one_apply_prime_pow hp, ← sigma_zero_apply,
    sigma_zero_apply_prime_pow hp]
  have h := local_ineq (p : ℝ) (by positivity) e
  have h' : (((∑ k ∈ range (e + 1), p ^ k) * (p ^ e * (e + 1) ^ 2) : ℕ) : ℝ) ≤
      (((∑ j ∈ range (e + 1), p ^ j * (j + 1)) ^ 2 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h'

/-- `σ(n) · n · τ(n)^2 ≤ M(n)^2` for every `n`, by multiplicativity. -/
lemma key (n : ℕ) :
    σ 1 n * (n * n.divisors.card ^ 2) ≤ (∑ d ∈ n.divisors, d * d.divisors.card) ^ 2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp _ => exact key_prime_pow hp e
  | zero => simp
  | one => simp
  | coprime a b _ _ hab iha ihb =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hab, M_mul hab,
      Nat.Coprime.card_divisors_mul hab]
    calc σ 1 a * σ 1 b * (a * b * (a.divisors.card * b.divisors.card) ^ 2)
        = (σ 1 a * (a * a.divisors.card ^ 2)) * (σ 1 b * (b * b.divisors.card ^ 2)) := by ring
      _ ≤ (∑ d ∈ a.divisors, d * d.divisors.card) ^ 2 *
          (∑ d ∈ b.divisors, d * d.divisors.card) ^ 2 := Nat.mul_le_mul iha ihb
      _ = ((∑ d ∈ a.divisors, d * d.divisors.card) *
          ∑ d ∈ b.divisors, d * d.divisors.card) ^ 2 := by ring

end OMA.Sol_OeisA245212_H1

open OMA.Sol_OeisA245212_H1 ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_OeisA245212_conjecture_R1_H1_R2_H3_R1.H1 := by
  intro h hh hlt
  rw [sigma_zero_apply] at hlt
  have hk := key h
  have ht : 0 < h.divisors.card := Finset.card_pos.mpr (Nat.nonempty_divisors.mpr hh.ne')
  have hsq := Nat.pow_lt_pow_left hlt (by norm_num : (2 : ℕ) ≠ 0)
  have hpos : 0 < h * h.divisors.card ^ 2 := by positivity
  have hlt2 : σ 1 h * (h * h.divisors.card ^ 2) < (4 * h) * (h * h.divisors.card ^ 2) := by
    calc σ 1 h * (h * h.divisors.card ^ 2) ≤ _ := hk
      _ < (2 * (h * h.divisors.card)) ^ 2 := hsq
      _ = (4 * h) * (h * h.divisors.card ^ 2) := by ring
  exact Nat.lt_of_mul_lt_mul_right hlt2
