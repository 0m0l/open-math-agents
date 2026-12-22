import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R1
import Mathlib

/-
# Robin estimates for the weighted product step in Lagarias' criterion
-- Credit: @queelius

Alexander Richard Towell, with Shannon (Codex, GPT-6).

The support and local exponent assumptions force divisibility by 4620,
so that the first possible input above 5040 is at least 9240. This avoids
the small exceptional range of Robin's inequality. We recover the two
multiplicative identities directly from the prime support, and isolate
the finite and analytic estimates at the cutoffs in Robin1984 v1.3.0.

The prime power and product calculations adapt the Apache-2.0 proof of
the sibling H1 by The-PotatoKing (@Arav-Bhandari), commit a8f1e1c7b0ee.
The cutoffs and cited results come from Jonas Whidden and contributors,
https://github.com/kimihiro64/Robin1984/tree/b359826e62c50b6cef55db4b2fcab793232498cc.
The analytic side is split into the prime formula, a critical-line
expansion including the second moment, and a weighted comparison.
With H = log n, the budget is (113/50) / (sqrt H * log H). The
excess logarithm plus the prime cost is strictly below that budget,
while the prime cost alone is at least the budget. These inequalities
are explicit hypotheses here. Each step has its own proof.
-/

namespace OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R1_H2_R1

open Real Finset
open scoped ArithmeticFunction.sigma

/-- The finite certificate range, starting at the first common tangent. -/
def H1 : Prop :=
  ∀ n : ℕ, 7560 ≤ n → log n < 74500 →
    (σ 1 n : ℝ) < exp eulerMascheroniConstant * n * log (log n)

open MeasureTheory Set

/-- Exact partial summation with a one-sided Euler correction. -/
def H2 : Prop :=
  ∃ M : ℝ, (∀ S : Finset ℕ, M - eulerMascheroniConstant ≤
        ∑ p ∈ S, if p.Prime then log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ) else 0) ∧
      ∀ x : ℝ, 2 ≤ x →
        IntegrableOn (fun t : ℝ => (Chebyshev.theta t - t) *
          ((1 / log t + 1 / (log t)^2) / t^2)) (Ioi x) ∧
        (∑ p ∈ Nat.primesLE ⌊x⌋₊, 1 / (p : ℝ)) =
          log (log x) + M + (Chebyshev.theta x - x) / (x * log x) -
            ∫ t in Ioi x, (Chebyshev.theta t - t) * ((1 / log t + 1 / (log t)^2) / t^2)

/-- Critical-line factorization, with zeros indexed with their multiplicities. -/
def H3 : Prop :=
  RiemannHypothesis → ∃ (ι : Type) (ρ : ι → ℂ) (c : ℂ),
    (∀ p, ρ p ≠ 0) ∧ (∀ p, (ρ p).re = 1/2) ∧
    Summable (fun p => (‖ρ p‖⁻¹) ^ (3/2 : ℝ)) ∧
    Summable (fun p => (‖ρ p‖⁻¹) ^ (2 : ℕ)) ∧
    (∑' p, (‖ρ p‖⁻¹) ^ (2 : ℕ)) = eulerMascheroniConstant + 2 - log (4 * π) ∧
    (-2 : ℂ) * c = (eulerMascheroniConstant : ℂ) + 2 - (log (4 * π) : ℂ) ∧
    ∀ s : ℂ, 1 < s.re → -deriv riemannZeta s / riemannZeta s =
      -c - (∑' p, (1 / (s - ρ p) + 1 / ρ p)) +
      1 / (s - 1) - (1/2 : ℂ) * log π + (1/2 : ℂ) * Complex.digamma (s / 2 + 1)

/-- Weighted explicit formula and the arithmetic cost comparison. -/
def H4 : Prop :=
  (∃ M : ℝ, (∀ S : Finset ℕ, M - eulerMascheroniConstant ≤
        ∑ p ∈ S, if p.Prime then log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ) else 0) ∧
      ∀ x : ℝ, 2 ≤ x →
        IntegrableOn (fun t : ℝ => (Chebyshev.theta t - t) *
          ((1 / log t + 1 / (log t)^2) / t^2)) (Ioi x) ∧
        (∑ p ∈ Nat.primesLE ⌊x⌋₊, 1 / (p : ℝ)) =
          log (log x) + M + (Chebyshev.theta x - x) / (x * log x) -
            ∫ t in Ioi x, (Chebyshev.theta t - t) * ((1 / log t + 1 / (log t)^2) / t^2)) →
  (∃ (ι : Type) (ρ : ι → ℂ) (c : ℂ),
    (∀ p, ρ p ≠ 0) ∧ (∀ p, (ρ p).re = 1/2) ∧
    Summable (fun p => (‖ρ p‖⁻¹) ^ (3/2 : ℝ)) ∧
    Summable (fun p => (‖ρ p‖⁻¹) ^ (2 : ℕ)) ∧
    (∑' p, (‖ρ p‖⁻¹) ^ (2 : ℕ)) = eulerMascheroniConstant + 2 - log (4 * π) ∧
    (-2 : ℂ) * c = (eulerMascheroniConstant : ℂ) + 2 - (log (4 * π) : ℂ) ∧
    ∀ s : ℂ, 1 < s.re → -deriv riemannZeta s / riemannZeta s =
      -c - (∑' p, (1 / (s - ρ p) + 1 / ρ p)) +
      1 / (s - 1) - (1/2 : ℂ) * log π + (1/2 : ℂ) * Complex.digamma (s / 2 + 1)) →
  ∀ n : ℕ, 74500 ≤ log n →
    let H := log n
    let b := 113 / 50 * (H^(-(1/2 : ℝ)) * (log H)⁻¹)
    let cost := ∑ p ∈ Nat.primesLE ⌊H / 2⌋₊, min (log p / (H * log H)) (((p : ℝ)⁻¹)^2)
    log ((σ 1 n : ℝ) / n) - eulerMascheroniConstant - log (log H) < b - cost ∧ b ≤ cost

theorem large_bound (primes : H2) (expansion : H3) (comparison : H4)
    (hRH : RiemannHypothesis) (n : ℕ) (hn : 74500 ≤ log n) :
    (σ 1 n : ℝ) < exp eulerMascheroniConstant * n * log (log n) := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    norm_num at hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hσ : 0 < (σ 1 n : ℝ) := by
    have hpos : 0 < σ 1 n := by
      rw [ArithmeticFunction.sigma_apply]
      exact Finset.sum_pos (fun i hi => pow_pos (Nat.pos_of_mem_divisors hi) _)
        ⟨1, Nat.one_mem_divisors.mpr hn0⟩
    exact_mod_cast hpos
  have hlog : 0 < log (log n) := log_pos (by linarith)
  obtain ⟨hUpper,hLower⟩ := comparison primes (expansion hRH) n hn
  have hlt : log ((σ 1 n : ℝ) / n) < eulerMascheroniConstant + log (log (log n)) := by
    exact sub_lt_iff_lt_add'.mp (sub_lt_iff_lt_add.mp
      (lt_of_lt_of_le hUpper (sub_nonpos.mpr hLower)) |>.trans_eq (zero_add _))
  rw [mul_right_comm, ← div_lt_iff₀ hn']
  apply (log_lt_log_iff (div_pos hσ hn') (mul_pos (exp_pos _) hlog)).mp
  rwa [log_mul (exp_pos _).ne' hlog.ne', log_exp]

private lemma power_limit {e x y : ℝ} (he : e ≤ 1 / 28) (hx : 1 ≤ x)
    (hy : 0 ≤ y) (h : x < y ^ (28 : ℕ)) : x ^ e < y := by
  by_contra! hbad
  have hle : y ^ (28 : ℕ) ≤ (x ^ e) ^ (28 : ℕ) := pow_le_pow_left₀ hy hbad 28
  rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ x)] at hle
  have hx' := Real.rpow_le_rpow_of_exponent_le hx (by norm_num; linarith : e * (↑(28 : ℕ) : ℝ) ≤ 1)
  rw [Real.rpow_one] at hx'
  exact h.not_ge (hle.trans hx')

private lemma product_formula (m : ℕ) (m0 : m ≠ 0) :
    (σ 1 m : ℝ) / m =
      (∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) *
        (∏ p ∈ m.primeFactors, (1 - ((p : ℝ) ^ (m.factorization p + 1))⁻¹)) := by
  have hs := ArithmeticFunction.isMultiplicative_sigma.multiplicative_factorization (σ 1) m0
  have hm' := Nat.prod_factorization_pow_eq_self m0
  rw [Finsupp.prod, Nat.support_factorization] at hs hm'
  conv_lhs => rw [hs]; arg 2; rw [← hm']
  push_cast
  rw [← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hgeom : (σ 1 (p ^ m.factorization p) : ℝ) =
      ((p : ℝ) ^ (m.factorization p + 1) - 1) / ((p : ℝ) - 1) := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hpp]
    push_cast
    exact geom_sum_eq (by exact_mod_cast hpp.one_lt.ne' : (p : ℝ) ≠ 1) _
  rw [hgeom]
  have p1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
  have d0 : (p : ℝ) - 1 ≠ 0 := by linarith
  have p0 : (p : ℝ) ≠ 0 := by linarith
  field_simp
  ring

set_option maxHeartbeats 750000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R1.H2 := by
  intro hfinite primes expansion comparison hRH m P hm _ _ hsupp e _ he hloc habsent
  have hP : 11 ≤ P := by
    by_contra! h
    have a := habsent 11 (by decide) h
    have b : (11 : ℝ) ^ e < 1 + 1 / 11 :=
      power_limit he (by norm_num) (by norm_num) (by norm_num)
    norm_num at a
    linarith
  have mem : ∀ p : ℕ, p ≤ 11 → p.Prime → p ∈ Nat.primesLE P :=
    fun p hp hpr => Nat.mem_primesLE.mpr ⟨hp.trans hP, hpr⟩
  have dvd : ∀ p : ℕ, p ≤ 11 → p.Prime → p ∣ m := by
    intro p hp hpr
    exact Nat.dvd_of_mem_primeFactors (hsupp.symm ▸ mem p hp hpr)
  have hpow : 2 ≤ m.factorization 2 := by
    obtain ⟨ha, hb, _⟩ := hloc 2 (mem 2 (by decide) (by decide))
    by_contra! h
    have h1 : m.factorization 2 = 1 := by omega
    have b : (2 : ℝ) ^ e < 7 / 6 :=
      power_limit he (by norm_num) (by norm_num) (by norm_num)
    rw [h1, Real.rpow_add (by norm_num : 0 < (↑(2 : ℕ) : ℝ)), Real.rpow_one] at hb
    norm_num at hb
    linarith
  have h4 : 4 ∣ m := (pow_dvd_pow (2 : ℕ) hpow).trans (Nat.ordProj_dvd m 2)
  have h3 := dvd 3 (by decide) (by decide)
  have h5 := dvd 5 (by decide) (by decide)
  have h7 := dvd 7 (by decide) (by decide)
  have h11 := dvd 11 (by decide) (by decide)
  have h12 : 12 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 4 3) h4 h3
  have h60 : 60 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 12 5) h12 h5
  have h420 : 420 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 60 7) h60 h7
  have h4620 : 4620 ∣ m :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 420 11) h420 h11
  have hlo : 7560 ≤ m := by
    obtain ⟨k, hmul⟩ := h4620
    clear * - hm hmul
    omega
  have hbound : (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * log (log m) := by
    rcases lt_or_ge (log m) 74500 with h | h
    · exact hfinite m hlo h
    · exact large_bound primes expansion comparison hRH m h
  have hmpos : 0 < m := lt_trans (by decide : 0 < 5040) hm
  rw [← hsupp, ← product_formula m hmpos.ne']
  have hlog : Real.log m = ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log p := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  rw [← hlog, div_lt_iff₀ (Nat.cast_pos.mpr hmpos)]
  exact hbound.trans_eq (by ring)

end OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R1_H2_R1
