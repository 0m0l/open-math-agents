import OMAReductions.R_Erdos1081_erdos_1081_variants_blomer_granville_R1_H2_R1
import Mathlib

-- Reduction Erdos1081.erdos_1081.variants.blomer_granville.R1.H2.R1.H2.R2 of step Erdos1081.erdos_1081.variants.blomer_granville.R1.H2.R1.H2
-- Credit: @ordinarybob

/-
Splits the Blomer-Granville non-square discriminant upper bound
(`OMA.R_Erdos1081_erdos_1081_variants_blomer_granville_R1_H2_R1.H2`) into two standard analytic
and sieve ingredients:
* `H1`: Explicit Mertens upper bound and uniform Dirichlet character prime-sum bounds for all
  primitive real characters `χ_{-d}` (`2 ≤ d ≤ Y` squarefree), allowing at most one Landau-Siegel
  exceptional discriminant `d₀` with a Siegel-free `L(1, χ) ≥ π / (q √q)` lower bound;
* `H2`: Explicit Mertens lower bound and generalized Selberg upper-bound sieve with Chernoff
  truncation for binary quadratic forms `u₁^2 v₁^3 + u₂^2 v₂^3 ≤ T` divisible by a squarefree
  modulus `m₀`.

Splitting `(v₁, v₂)` at `D = v₁ v₂ = (log x)^(0.44)` and splitting small `D` by the number of
splitting prime factors `p ≤ z₀` of `n` (via a Halberstam-Richert multiplicative upper bound in
Case 1 and the Selberg sieve in Case 2, with separate accounting for the at-most-one exceptional
squarefree part `d₀`), `theorem main` derives
`OMA.R_Erdos1081_erdos_1081_variants_blomer_granville_R1_H2_R1.H2`.
-/

namespace OMA.R_Erdos1081_erdos_1081_variants_blomer_granville_R1_H2_R1_H2_R2

open Real Finset
open scoped Classical

def H1 : Prop :=
  (∀ X : ℕ, Real.exp 20 ≤ (X : ℝ) →
    ∑ q ∈ (Finset.Icc 1 X).filter Nat.Prime, (1 : ℝ) / (q : ℝ) ≤
      Real.log (Real.log (X : ℝ)) + 90) ∧
  (∃ (sqfreePart : ℕ → ℕ) (chiNegDInt : ℕ → ℕ → ℤ),
    (∀ n, 0 < sqfreePart n) ∧
    (∀ n, Squarefree (sqfreePart n)) ∧
    (∀ n, 0 < n → sqfreePart n ∣ n) ∧
    (∀ n, 0 < n → ¬ IsSquare n → 2 ≤ sqfreePart n) ∧
    (∀ D p : ℕ, 0 < D → p.Prime → ¬ p ∣ D →
      jacobiSym (-(D : ℤ)) p = jacobiSym (-(sqfreePart D : ℤ)) p) ∧
    (∀ d n, chiNegDInt d n = 0 ∨ chiNegDInt d n = 1 ∨ chiNegDInt d n = -1) ∧
    (∀ d p : ℕ, Squarefree d → Odd p → chiNegDInt d p = jacobiSym (-(d : ℤ)) p) ∧
    (∀ Y : ℝ, Real.exp (10 ^ 9 : ℝ) ≤ Y →
      ∀ Z : ℕ, 5000 * Real.log Y ≤ Real.log (Z : ℝ) →
      (1 / Real.log (Z : ℝ)) * (2 * (Real.log (4 * Y)) ^ 2 + 40) ≤ 1 / ((4 * Y) * Real.sqrt (4 * Y)) →
      ∃ d₀ : ℕ,
        (∀ d : ℕ, Squarefree d → 2 ≤ d → (d : ℝ) ≤ Y →
          ∑ q ∈ (Finset.Icc 1 Z).filter Nat.Prime, (chiNegDInt d q : ℝ) / (q : ℝ) ≤
            Real.log (Real.log (4 * Y) + 3) + 9) ∧
        (∀ d : ℕ, Squarefree d → 2 ≤ d → (d : ℝ) ≤ Y → d ≠ d₀ →
          -(2 * Real.log (Real.log Y) + 200) ≤
            ∑ q ∈ (Finset.Icc 1 Z).filter Nat.Prime, (chiNegDInt d q : ℝ) / (q : ℝ)) ∧
        (Squarefree d₀ → 2 ≤ d₀ → (d₀ : ℝ) ≤ Y →
          -(3 / 2 : ℝ) * Real.log (4 * (d₀ : ℝ)) - 10 ≤
            ∑ q ∈ (Finset.Icc 1 Z).filter Nat.Prime, (chiNegDInt d₀ q : ℝ) / (q : ℝ))))

def H2 : Prop :=
  (∀ X : ℕ, 2 ≤ X →
    Real.log (Real.log (X : ℝ)) - 2 ≤
      ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ∧
  (∀ (c₁ c₂ m₀ : ℕ), 1 ≤ c₁ → 1 ≤ c₂ → 1 ≤ m₀ → Squarefree m₀ →
    (∀ q ∈ m₀.primeFactors, ¬ q ∣ c₁) →
    (∀ q ∈ m₀.primeFactors, jacobiSym (-(c₁ * c₂ : ℤ)) q = 1) →
    ∀ (L : Finset ℕ) (z₀ M D : ℕ) (T : ℝ),
      (∀ ℓ ∈ L, ℓ.Prime ∧ 3 ≤ ℓ ∧ ¬ ℓ ∣ c₁ ∧ ¬ ℓ ∣ c₂ ∧ ¬ ℓ ∣ m₀ ∧ jacobiSym (-(c₁ * c₂ : ℤ)) ℓ = 1 ∧ ℓ ≤ z₀) →
      1 ≤ z₀ → 1 ≤ D → z₀ ^ M ≤ D → 0 ≤ T →
      0 < (∏ ℓ ∈ L, (1 + (2 * (ℓ : ℝ) - 1) / (((ℓ : ℝ) - 1) ^ 2))) -
        ((1 : ℝ) / 2) ^ M * (∏ ℓ ∈ L, (1 + 2 * ((2 * (ℓ : ℝ) - 1) / (((ℓ : ℝ) - 1) ^ 2)))) →
      let B := ⌊Real.sqrt T⌋₊
      let S := (Finset.Icc 1 B ×ˢ Finset.Icc 1 B).filter fun ab =>
        m₀ ∣ ab.1 ^ 2 * c₁ ^ 3 + ab.2 ^ 2 * c₂ ^ 3 ∧
        (ab.1 : ℝ) ^ 2 * (c₁ : ℝ) ^ 3 + (ab.2 : ℝ) ^ 2 * (c₂ : ℝ) ^ 3 ≤ T ∧
        ∀ ℓ ∈ L, ¬ ℓ ∣ ab.1 ^ 2 * c₁ ^ 3 + ab.2 ^ 2 * c₂ ^ 3
      (S.card : ℝ) ≤ (2 : ℝ) ^ m₀.primeFactors.card *
        ((Real.pi * T / ((m₀ : ℝ) * ((c₁ * c₂ : ℕ) : ℝ) ^ (3 / 2 : ℝ))) /
          ((∏ ℓ ∈ L, (1 + (2 * (ℓ : ℝ) - 1) / (((ℓ : ℝ) - 1) ^ 2))) -
            ((1 : ℝ) / 2) ^ M * (∏ ℓ ∈ L, (1 + 2 * ((2 * (ℓ : ℝ) - 1) / (((ℓ : ℝ) - 1) ^ 2))))) +
          50 * (D : ℝ) ^ 4 * (Real.sqrt (T / (m₀ : ℝ)) + 1)))

section Helpers

private lemma inv_sq_sum_le_one (N : ℕ) :
    ∑ n ∈ Icc 2 N, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 := by
  have hle : ∀ n ∈ Icc 2 N, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) := by
    intro n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
    have h1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) < (n : ℝ) := by linarith
    rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (mul_pos h1 h2)]
    nlinarith
  calc ∑ n ∈ Icc 2 N, (1 : ℝ) / ((n : ℝ) ^ 2)
      ≤ ∑ n ∈ Icc 2 N, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := sum_le_sum hle
    _ ≤ 1 := by
      cases N with
      | zero => simp
      | succ M =>
        cases M with
        | zero => simp
        | succ K =>
          have htel : ∑ n ∈ Icc 2 (K + 2), (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
              1 - 1 / ((K + 2 : ℕ) : ℝ) := by
            clear hle
            induction K with
            | zero => norm_num
            | succ k ih =>
              rw [show k + 1 + 2 = (k + 2) + 1 by omega, sum_Icc_succ_top (by omega), ih]
              push_cast
              ring
          rw [htel]
          have : (0 : ℝ) ≤ 1 / ((K + 2 : ℕ) : ℝ) := by positivity
          linarith

private lemma harmonic_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · norm_num
    · rw [sum_Icc_succ_top (by omega)]
      have ih' := ih (by omega)
      have hstep : 1 / ((k + 2 : ℕ) : ℝ) ≤
          Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) := by
        have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
        have hk2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
        have h := Real.log_le_sub_one_of_pos (div_pos hk1 hk2)
        rw [Real.log_div hk1.ne' hk2.ne'] at h
        have heq : ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 = -(1 / ((k + 2 : ℕ) : ℝ)) := by
          field_simp [hk2.ne']
          push_cast; ring
        linarith
      linarith

private lemma prime_dvd_prod_primes_iff {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime) {p : ℕ} (hp : p.Prime) :
    p ∣ ∏ q ∈ s, q ↔ p ∈ s := by
  constructor
  · intro h
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hp (hs q hq)).mp hpq]
  · intro h
    exact Finset.dvd_prod_of_mem _ h

private lemma squarefree_prod_primes (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime) :
    Squarefree (∏ q ∈ s, q) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p t hpt ih =>
    have hp : p.Prime := hs p (mem_insert_self p t)
    have ht : ∀ q ∈ t, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    rw [Finset.prod_insert hpt]
    have hcop : Nat.Coprime p (∏ q ∈ t, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (ht q hq)).mpr fun heq => hpt (heq ▸ hq)
    exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ih ht⟩

private lemma primeFactors_prod_primes (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime) :
    (∏ q ∈ s, q).primeFactors = s := by
  have hsf := squarefree_prod_primes s hs
  ext q
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hq, hdvd, _⟩; exact (prime_dvd_prod_primes_iff hs hq).mp hdvd
  · intro hq; exact ⟨hs q hq, (prime_dvd_prod_primes_iff hs (hs q hq)).mpr hq, hsf.ne_zero⟩


open Real Finset Set

private structure PartDInputs where
  sqfreePart : ℕ → ℕ
  sqfreePart_pos : ∀ n, 0 < sqfreePart n
  sqfreePart_squarefree : ∀ n, Squarefree (sqfreePart n)
  sqfreePart_dvd : ∀ {n}, 0 < n → sqfreePart n ∣ n
  two_le_sqfreePart_of_not_isSquare : ∀ {n}, 0 < n → ¬ IsSquare n → 2 ≤ sqfreePart n
  jacobiSym_neg_eq_sqfreePart : ∀ {D p : ℕ}, 0 < D → p.Prime → ¬ p ∣ D →
    jacobiSym (-(D : ℤ)) p = jacobiSym (-(sqfreePart D : ℤ)) p
  chiNegDInt : ℕ → ℕ → ℤ
  chiNegDInt_values : ∀ d n, chiNegDInt d n = 0 ∨ chiNegDInt d n = 1 ∨ chiNegDInt d n = -1
  chiNegDInt_eq_jacobiSym_neg : ∀ {d p : ℕ}, Squarefree d → Odd p →
    chiNegDInt d p = jacobiSym (-(d : ℤ)) p
  mertens_upper_exact : ∀ {X : ℕ}, Real.exp 20 ≤ (X : ℝ) →
    ∑ q ∈ (Finset.Icc 1 X).filter Nat.Prime, (1 : ℝ) / (q : ℝ) ≤ Real.log (Real.log (X : ℝ)) + 90
  all_d_char_prime_sum_bounds : ∀ {Y : ℝ}, Real.exp (10 ^ 9 : ℝ) ≤ Y →
    ∀ {Z : ℕ}, 5000 * Real.log Y ≤ Real.log (Z : ℝ) →
    (1 / Real.log (Z : ℝ)) * (2 * (Real.log (4 * Y)) ^ 2 + 40) ≤ 1 / ((4 * Y) * Real.sqrt (4 * Y)) →
    ∃ d₀ : ℕ,
      (∀ d : ℕ, Squarefree d → 2 ≤ d → (d : ℝ) ≤ Y →
        ∑ q ∈ (Finset.Icc 1 Z).filter Nat.Prime, (chiNegDInt d q : ℝ) / (q : ℝ) ≤
          Real.log (Real.log (4 * Y) + 3) + 9) ∧
      (∀ d : ℕ, Squarefree d → 2 ≤ d → (d : ℝ) ≤ Y → d ≠ d₀ →
        -(2 * Real.log (Real.log Y) + 200) ≤
          ∑ q ∈ (Finset.Icc 1 Z).filter Nat.Prime, (chiNegDInt d q : ℝ) / (q : ℝ)) ∧
      (Squarefree d₀ → 2 ≤ d₀ → (d₀ : ℝ) ≤ Y →
        -(3 / 2 : ℝ) * Real.log (4 * (d₀ : ℝ)) - 10 ≤
          ∑ q ∈ (Finset.Icc 1 Z).filter Nat.Prime, (chiNegDInt d₀ q : ℝ) / (q : ℝ))
  mertens_lower_Icc : ∀ (X : ℕ), 2 ≤ X →
    Real.log (Real.log (X : ℝ)) - 2 ≤ ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
  harmonic_le_one_add_log : ∀ (N : ℕ), 1 ≤ N →
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (N : ℝ)
  inv_sq_sum_le_one : ∀ (N : ℕ), ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1
  squarefree_prod_primes : ∀ (s : Finset ℕ), (∀ q ∈ s, q.Prime) → Squarefree (∏ q ∈ s, q)
  primeFactors_prod_primes : ∀ (s : Finset ℕ), (∀ q ∈ s, q.Prime) → (∏ q ∈ s, q).primeFactors = s
  selberg_quad_upper_chernoff_gen : ∀ {c₁ c₂ m₀ : ℕ}, 1 ≤ c₁ → 1 ≤ c₂ →
    1 ≤ m₀ → Squarefree m₀ →
    (∀ q ∈ m₀.primeFactors, ¬ q ∣ c₁) →
    (∀ q ∈ m₀.primeFactors, jacobiSym (-(c₁ * c₂ : ℤ)) q = 1) →
    ∀ {L : Finset ℕ} {z₀ M D : ℕ} {T : ℝ},
    (∀ ℓ ∈ L, ℓ.Prime ∧ 3 ≤ ℓ ∧ ¬ ℓ ∣ c₁ ∧ ¬ ℓ ∣ c₂ ∧ ¬ ℓ ∣ m₀ ∧ jacobiSym (-(c₁ * c₂ : ℤ)) ℓ = 1 ∧ ℓ ≤ z₀) →
    1 ≤ z₀ → 1 ≤ D → z₀ ^ M ≤ D → 0 ≤ T →
    0 < (∏ ℓ ∈ L, (1 + (2 * (ℓ : ℝ) - 1) / (((ℓ : ℝ) - 1) ^ 2))) -
      ((1 : ℝ) / 2) ^ M * (∏ ℓ ∈ L, (1 + 2 * ((2 * (ℓ : ℝ) - 1) / (((ℓ : ℝ) - 1) ^ 2)))) →
    let B := ⌊Real.sqrt T⌋₊
    let S := (Finset.Icc 1 B ×ˢ Finset.Icc 1 B).filter fun ab =>
      m₀ ∣ ab.1 ^ 2 * c₁ ^ 3 + ab.2 ^ 2 * c₂ ^ 3 ∧
      (ab.1 : ℝ) ^ 2 * (c₁ : ℝ) ^ 3 + (ab.2 : ℝ) ^ 2 * (c₂ : ℝ) ^ 3 ≤ T ∧
      ∀ ℓ ∈ L, ¬ ℓ ∣ ab.1 ^ 2 * c₁ ^ 3 + ab.2 ^ 2 * c₂ ^ 3
    (S.card : ℝ) ≤ (2 : ℝ) ^ m₀.primeFactors.card *
      ((Real.pi * T / ((m₀ : ℝ) * ((c₁ * c₂ : ℕ) : ℝ) ^ (3 / 2 : ℝ))) /
        ((∏ ℓ ∈ L, (1 + (2 * (ℓ : ℝ) - 1) / (((ℓ : ℝ) - 1) ^ 2))) -
          ((1 : ℝ) / 2) ^ M * (∏ ℓ ∈ L, (1 + 2 * ((2 * (ℓ : ℝ) - 1) / (((ℓ : ℝ) - 1) ^ 2))))) +
        50 * (D : ℝ) ^ 4 * (Real.sqrt (T / (m₀ : ℝ)) + 1))

/- ### 1. Inert primes divide `u₁^2 v₁^3 + u₂^2 v₂^3` to an even power -/

private lemma even_padicValNat_of_jacobiSym_neg_one {p v₁ v₂ : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hpv1 : ¬ p ∣ v₁) (hpv2 : ¬ p ∣ v₂)
    (hJ : jacobiSym (-(v₁ * v₂ : ℤ)) p = -1) :
    ∀ n : ℕ, 0 < n → ∀ u₁ u₂ : ℕ, n = u₁ ^ 2 * v₁ ^ 3 + u₂ ^ 2 * v₂ ^ 3 →
      Even (padicValNat p n) := by
  have : Fact p.Prime := ⟨hp⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn u₁ u₂ hneq
    by_cases hpd : p ∣ n
    · have hpu2 : p ∣ u₂ := by
        by_contra hnu2
        have hv1_ne : (v₁ : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
        have hv2_ne : (v₂ : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
        have hu2_ne : (u₂ : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
        have hmod : ((u₁ : ZMod p) ^ 2 * (v₁ : ZMod p) ^ 3 + (u₂ : ZMod p) ^ 2 * (v₂ : ZMod p) ^ 3) = 0 := by
          have h0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hpd
          rw [hneq] at h0; push_cast at h0; exact h0
        set rZ : ZMod p := ((u₁ : ZMod p) * (v₁ : ZMod p) ^ 2) / ((u₂ : ZMod p) * (v₂ : ZMod p))
        have hrZ_sq : rZ ^ 2 = -((v₁ : ZMod p) * (v₂ : ZMod p)) := by
          dsimp only [rZ]
          have hden : (u₂ : ZMod p) * (v₂ : ZMod p) ≠ 0 := mul_ne_zero hu2_ne hv2_ne
          rw [div_pow, div_eq_iff (pow_ne_zero 2 hden)]
          have hmul : (v₁ : ZMod p) * ((u₁ : ZMod p) ^ 2 * (v₁ : ZMod p) ^ 3 +
              (u₂ : ZMod p) ^ 2 * (v₂ : ZMod p) ^ 3) = 0 := by rw [hmod, mul_zero]
          linear_combination hmul
        have hdvd_sq : (p : ℤ) ∣ ((rZ.val : ℤ) ^ 2) - (-(v₁ * v₂ : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast; rw [ZMod.natCast_zmod_val, hrZ_sq]; ring
        have hJ_eq : jacobiSym (-(v₁ * v₂ : ℤ)) p = jacobiSym ((rZ.val : ℤ) ^ 2) p := by
          have hmod_eq : (-(v₁ * v₂ : ℤ)) % (p : ℤ) = ((rZ.val : ℤ) ^ 2) % (p : ℤ) := by
            symm; exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd_sq)
          rw [jacobiSym.mod_left (-(v₁ * v₂ : ℤ)) p, hmod_eq, ← jacobiSym.mod_left]
        rw [hJ_eq, jacobiSym.pow_left] at hJ
        have hnn : (0 : ℤ) ≤ jacobiSym (rZ.val : ℤ) p ^ 2 := sq_nonneg _
        omega
      have hpu1 : p ∣ u₁ := by
        obtain ⟨k₂, rfl⟩ := hpu2
        have h1 : p ∣ u₁ ^ 2 * v₁ ^ 3 := by
          have h2 : p ∣ (p * k₂) ^ 2 * v₂ ^ 3 :=
            dvd_mul_of_dvd_left (dvd_pow (dvd_mul_right p k₂) (by norm_num)) _
          have h3 : p ∣ u₁ ^ 2 * v₁ ^ 3 + (p * k₂) ^ 2 * v₂ ^ 3 := hneq ▸ hpd
          exact (Nat.dvd_add_left h2).mp h3
        rcases hp.dvd_mul.mp h1 with h | h
        · exact hp.dvd_of_dvd_pow h
        · exact absurd (hp.dvd_of_dvd_pow h) hpv1
      obtain ⟨k₁, rfl⟩ := hpu1
      obtain ⟨k₂, rfl⟩ := hpu2
      set n' : ℕ := k₁ ^ 2 * v₁ ^ 3 + k₂ ^ 2 * v₂ ^ 3
      have hmul : n = p ^ 2 * n' := by rw [hneq]; dsimp only [n']; ring
      have hn'_pos : 0 < n' := by
        by_contra h0; push Not at h0
        have : n' = 0 := by omega
        rw [this, mul_zero] at hmul; omega
      have hn'_lt : n' < n := by
        have hp2 : 4 ≤ p ^ 2 := by nlinarith
        nlinarith
      have hih := ih n' hn'_lt hn'_pos k₁ k₂ rfl
      rw [hmul, padicValNat.mul (pow_ne_zero 2 hp.ne_zero) hn'_pos.ne',
          padicValNat.prime_pow 2]
      exact even_two.add hih
    · rw [padicValNat.eq_zero_of_not_dvd hpd]; exact ⟨0, rfl⟩

/- ### 2. Elementary multiplicative-function upper bound -/

private lemma log_le_four_rpow_quarter {Y : ℝ} (hY : 1 ≤ Y) :
    Real.log Y ≤ 4 * Y ^ (1 / 4 : ℝ) := by
  have hYpos : 0 < Y := by linarith
  have hq : 0 < Y ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hYpos _
  have h1 := Real.log_le_sub_one_of_pos hq
  rw [Real.log_rpow hYpos] at h1
  linarith

private lemma primePow_log_sum_le {Y : ℝ} (hY : 1 ≤ Y) :
    ∑ p ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
      ∑ e ∈ (Finset.Icc 1 (Nat.log 2 ⌊Y⌋₊)).filter (fun e => p ^ e ≤ ⌊Y⌋₊),
        (e : ℝ) * Real.log (p : ℝ) ≤ 36 * Y := by
  set N : ℕ := ⌊Y⌋₊
  have hN_le : (N : ℝ) ≤ Y := Nat.floor_le (by linarith)
  have hYpos : 0 < Y := by linarith
  set P := (Finset.Icc 1 N).filter Nat.Prime
  set E := Nat.log 2 N
  -- Split e = 1 vs e ≥ 2
  have hsplit : ∀ p ∈ P,
      ∑ e ∈ (Finset.Icc 1 E).filter (fun e => p ^ e ≤ N), (e : ℝ) * Real.log (p : ℝ) ≤
        Real.log (p : ℝ) +
          ∑ e ∈ (Finset.Icc 2 E).filter (fun e => p ^ e ≤ N), (e : ℝ) * Real.log (p : ℝ) := by
    intro p hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_le)
    have hsub : (Finset.Icc 1 E).filter (fun e => p ^ e ≤ N) ⊆
        insert 1 ((Finset.Icc 2 E).filter (fun e => p ^ e ≤ N)) := by
      intro e he
      have hm := Finset.mem_filter.mp he
      have hi := Finset.mem_Icc.mp hm.1
      by_cases he1 : e = 1
      · subst he1; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hi.2⟩, hm.2⟩)
    have h1not : 1 ∉ (Finset.Icc 2 E).filter (fun e => p ^ e ≤ N) := by
      intro h; have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1; omega
    calc ∑ e ∈ (Finset.Icc 1 E).filter (fun e => p ^ e ≤ N), (e : ℝ) * Real.log (p : ℝ)
        ≤ ∑ e ∈ insert 1 ((Finset.Icc 2 E).filter (fun e => p ^ e ≤ N)), (e : ℝ) * Real.log (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => mul_nonneg (Nat.cast_nonneg e) hlogp_nn
      _ = Real.log (p : ℝ) + ∑ e ∈ (Finset.Icc 2 E).filter (fun e => p ^ e ≤ N), (e : ℝ) * Real.log (p : ℝ) := by
          rw [Finset.sum_insert h1not, Nat.cast_one, one_mul]
  have hsum1 : ∑ p ∈ P, Real.log (p : ℝ) ≤ 2 * Y := by
    have hP_sub : P ⊆ Nat.primesLE N := by
      intro p hp
      have hm := Finset.mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨(Finset.mem_Icc.mp hm.1).2, hm.2⟩
    have hlog4 : Real.log 4 ≤ 2 := by
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        have he1 : (2.5 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hsq : (2.5 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) he1 2
        rw [← Real.exp_nat_mul] at hsq; norm_num at hsq ⊢; linarith
      calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h4
        _ = 2 := Real.log_exp 2
    calc ∑ p ∈ P, Real.log (p : ℝ)
        ≤ ∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun p hp _ =>
            Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le)
      _ = Chebyshev.theta (N : ℝ) := (Chebyshev.theta_eq_sum_primesLE_log N).symm
      _ ≤ Real.log 4 * (N : ℝ) := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N)
      _ ≤ 2 * Y := by nlinarith [Nat.cast_nonneg (α := ℝ) N, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have hsum2 : ∑ p ∈ P, ∑ e ∈ (Finset.Icc 2 E).filter (fun e => p ^ e ≤ N), (e : ℝ) * Real.log (p : ℝ) ≤ 34 * Y := by
    set S2 := P.filter (fun p => p ≤ ⌊Real.sqrt Y⌋₊)
    have hzero : ∀ p ∈ P, p ∉ S2 →
        ∑ e ∈ (Finset.Icc 2 E).filter (fun e => p ^ e ≤ N), (e : ℝ) * Real.log (p : ℝ) = 0 := by
      intro p hp hnot
      have hgt : ⌊Real.sqrt Y⌋₊ < p := by
        by_contra hle; exact hnot (Finset.mem_filter.mpr ⟨hp, by omega⟩)
      have hemp : (Finset.Icc 2 E).filter (fun e => p ^ e ≤ N) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e he hle
        have he2 : 2 ≤ e := (Finset.mem_Icc.mp he).1
        have hp2_le : p ^ 2 ≤ N := (Nat.pow_le_pow_right (Finset.mem_filter.mp hp).2.pos he2).trans hle
        have hp2R : (p : ℝ) ^ 2 ≤ Y := by
          have : ((p ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hp2_le
          push_cast at this; linarith
        have hp_le_sq : (p : ℝ) ≤ Real.sqrt Y := by
          rw [← Real.sqrt_sq (Nat.cast_nonneg p)]; exact Real.sqrt_le_sqrt hp2R
        have : p ≤ ⌊Real.sqrt Y⌋₊ := Nat.le_floor hp_le_sq
        omega
      rw [hemp, Finset.sum_empty]
    have hE_le : (E : ℝ) ≤ 2 * Real.log Y := by
      by_cases hE0 : E = 0
      · rw [hE0, Nat.cast_zero]; exact mul_nonneg (by norm_num) (Real.log_nonneg hY)
      · have hN1 : 1 ≤ N := by
          by_contra h0; have : N = 0 := by omega
          dsimp only [E] at hE0; rw [this, Nat.log_zero_right] at hE0; exact hE0 rfl
        have hpow : (2 : ℕ) ^ E ≤ N := Nat.pow_log_le_self 2 (by omega)
        have hpowR : (2 : ℝ) ^ E ≤ Y := (by exact_mod_cast hpow : (2 : ℝ) ^ E ≤ (N : ℝ)).trans hN_le
        have hlog : (E : ℝ) * Real.log 2 ≤ Real.log Y := by
          calc (E : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ E) := (Real.log_pow 2 E).symm
            _ ≤ Real.log Y := Real.log_le_log (by positivity) hpowR
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
            have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
            have he1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
            nlinarith [hsq, he1, Real.exp_pos (1 / 2 : ℝ)]
          exact (Real.le_log_iff_exp_le (by norm_num)).mpr hexp
        nlinarith [Nat.cast_nonneg (α := ℝ) E]
    have hinner : ∀ p ∈ S2,
        ∑ e ∈ (Finset.Icc 2 E).filter (fun e => p ^ e ≤ N), (e : ℝ) * Real.log (p : ℝ) ≤
          2 * (Real.log Y) ^ 2 := by
      intro p hp
      have hpp : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hterm : ∀ e ∈ (Finset.Icc 2 E).filter (fun e => p ^ e ≤ N),
          (e : ℝ) * Real.log (p : ℝ) ≤ Real.log Y := by
        intro e he
        have hle : p ^ e ≤ N := (Finset.mem_filter.mp he).2
        have hpeR : (p : ℝ) ^ e ≤ Y := (by exact_mod_cast hle : (p : ℝ) ^ e ≤ (N : ℝ)).trans hN_le
        calc (e : ℝ) * Real.log (p : ℝ) = Real.log ((p : ℝ) ^ e) := (Real.log_pow (p : ℝ) e).symm
          _ ≤ Real.log Y := Real.log_le_log (pow_pos (by exact_mod_cast hpp.pos) e) hpeR
      have hcard : (((Finset.Icc 2 E).filter (fun e => p ^ e ≤ N)).card : ℝ) ≤ (E : ℝ) := by
        have h1 : ((Finset.Icc 2 E).filter (fun e => p ^ e ≤ N)).card ≤ (Finset.Icc 1 E).card :=
          Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.Icc_subset_Icc (by omega) le_rfl))
        rw [Nat.card_Icc] at h1; exact_mod_cast (by omega : ((Finset.Icc 2 E).filter (fun e => p ^ e ≤ N)).card ≤ E)
      calc ∑ e ∈ (Finset.Icc 2 E).filter (fun e => p ^ e ≤ N), (e : ℝ) * Real.log (p : ℝ)
          ≤ ∑ _e ∈ (Finset.Icc 2 E).filter (fun e => p ^ e ≤ N), Real.log Y := Finset.sum_le_sum hterm
        _ = (((Finset.Icc 2 E).filter (fun e => p ^ e ≤ N)).card : ℝ) * Real.log Y := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * Real.log Y) * Real.log Y :=
            mul_le_mul_of_nonneg_right (hcard.trans hE_le) (Real.log_nonneg hY)
        _ = 2 * (Real.log Y) ^ 2 := by ring
    have hS2_card : (S2.card : ℝ) ≤ Real.sqrt Y := by
      have hsub : S2 ⊆ Finset.Icc 1 ⌊Real.sqrt Y⌋₊ := fun p hp =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1,
          (Finset.mem_filter.mp hp).2⟩
      have h1 : S2.card ≤ (Finset.Icc 1 ⌊Real.sqrt Y⌋₊).card := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h1
      exact (by exact_mod_cast (by omega : S2.card ≤ ⌊Real.sqrt Y⌋₊) : (S2.card : ℝ) ≤ (⌊Real.sqrt Y⌋₊ : ℝ)).trans
        (Nat.floor_le (Real.sqrt_nonneg Y))
    have hsq_log : Real.sqrt Y * (Real.log Y) ^ 2 ≤ 16 * Y := by
      have hlog4 := log_le_four_rpow_quarter hY
      have hlog_nn : 0 ≤ Real.log Y := Real.log_nonneg hY
      have hsq1 : (Real.log Y) ^ 2 ≤ 16 * Real.sqrt Y := by
        have h1 : (Real.log Y) ^ 2 ≤ (4 * Y ^ (1 / 4 : ℝ)) ^ 2 := sq_le_sq' (by linarith [Real.rpow_nonneg hYpos.le (1 / 4 : ℝ)]) hlog4
        have h2 : (Y ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt Y := by
          rw [← Real.rpow_natCast (Y ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hYpos.le, Real.sqrt_eq_rpow]
          congr 1; norm_num
        nlinarith [h1, h2]
      have hsq_sq : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt hYpos.le
      nlinarith [hsq1, hsq_sq, Real.sqrt_nonneg Y]
    calc ∑ p ∈ P, ∑ e ∈ (Finset.Icc 2 E).filter (fun e => p ^ e ≤ N), (e : ℝ) * Real.log (p : ℝ)
        = ∑ p ∈ S2, ∑ e ∈ (Finset.Icc 2 E).filter (fun e => p ^ e ≤ N), (e : ℝ) * Real.log (p : ℝ) :=
          (Finset.sum_subset (Finset.filter_subset _ P) hzero).symm
      _ ≤ ∑ _p ∈ S2, (2 * (Real.log Y) ^ 2) := Finset.sum_le_sum hinner
      _ = (S2.card : ℝ) * (2 * (Real.log Y) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.sqrt Y * (2 * (Real.log Y) ^ 2) := mul_le_mul_of_nonneg_right hS2_card (by positivity)
      _ = 2 * (Real.sqrt Y * (Real.log Y) ^ 2) := by ring
      _ ≤ 2 * (16 * Y) := by linarith
      _ ≤ 34 * Y := by linarith
  calc ∑ p ∈ P, ∑ e ∈ (Finset.Icc 1 E).filter (fun e => p ^ e ≤ N), (e : ℝ) * Real.log (p : ℝ)
      ≤ ∑ p ∈ P, (Real.log (p : ℝ) + ∑ e ∈ (Finset.Icc 2 E).filter (fun e => p ^ e ≤ N), (e : ℝ) * Real.log (p : ℝ)) :=
        Finset.sum_le_sum hsplit
    _ = (∑ p ∈ P, Real.log (p : ℝ)) +
          ∑ p ∈ P, ∑ e ∈ (Finset.Icc 2 E).filter (fun e => p ^ e ≤ N), (e : ℝ) * Real.log (p : ℝ) :=
        Finset.sum_add_distrib
    _ ≤ 2 * Y + 34 * Y := add_le_add hsum1 hsum2
    _ = 36 * Y := by ring

private noncomputable def gpFn (Lplus Lminus : Finset ℕ) (a : ℝ) (p e : ℕ) : ℝ :=
  if e = 0 then 1
  else if p ∈ Lplus then a
  else if p ∈ Lminus ∧ Odd e then 0
  else 1

private noncomputable def gFn (Lplus Lminus : Finset ℕ) (a : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, gpFn Lplus Lminus a p (n.factorization p)

private lemma gpFn_nonneg {Lplus Lminus : Finset ℕ} {a : ℝ} (ha : 0 ≤ a) (p e : ℕ) :
    0 ≤ gpFn Lplus Lminus a p e := by
  unfold gpFn; split_ifs <;> linarith

private lemma gpFn_le_two {Lplus Lminus : Finset ℕ} {a : ℝ} (ha : a ≤ 2) (p e : ℕ) :
    gpFn Lplus Lminus a p e ≤ 2 := by
  unfold gpFn; split_ifs <;> linarith

private lemma gFn_nonneg {Lplus Lminus : Finset ℕ} {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ gFn Lplus Lminus a n := by
  unfold gFn; split_ifs
  · exact le_rfl
  · exact Finset.prod_nonneg fun p _ => gpFn_nonneg ha p _

private lemma gFn_one (Lplus Lminus : Finset ℕ) (a : ℝ) : gFn Lplus Lminus a 1 = 1 := by
  simp [gFn]

private lemma gFn_mul_coprime {Lplus Lminus : Finset ℕ} {a : ℝ} {m k : ℕ}
    (hm : m ≠ 0) (hk : k ≠ 0) (hcop : m.Coprime k) :
    gFn Lplus Lminus a (m * k) = gFn Lplus Lminus a m * gFn Lplus Lminus a k := by
  unfold gFn
  rw [if_neg (mul_ne_zero hm hk), if_neg hm, if_neg hk]
  rw [Nat.primeFactors_mul hm hk, Finset.prod_union hcop.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.factorization_mul hm hk, Finsupp.add_apply]
    have h0 : k.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (fun h => Finset.disjoint_left.mp hcop.disjoint_primeFactors hp (Nat.support_factorization k ▸ h))
    rw [h0, add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.factorization_mul hm hk, Finsupp.add_apply]
    have h0 : m.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (fun h => Finset.disjoint_right.mp hcop.disjoint_primeFactors hp (Nat.support_factorization m ▸ h))
    rw [h0, zero_add]

private lemma gFn_prime_pow {Lplus Lminus : Finset ℕ} {a : ℝ} {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    gFn Lplus Lminus a (p ^ e) = gpFn Lplus Lminus a p e := by
  unfold gFn
  rw [if_neg (pow_ne_zero e hp.ne_zero), Nat.primeFactors_pow p (by omega), hp.primeFactors,
      Finset.prod_singleton, hp.factorization_pow, Finsupp.single_eq_same]

private lemma gFn_le_self {Lplus Lminus : Finset ℕ} {a : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2)
    {n : ℕ} (hn : 1 ≤ n) : gFn Lplus Lminus a n ≤ (n : ℝ) := by
  unfold gFn; rw [if_neg (by omega)]
  have h1 : ∏ p ∈ n.primeFactors, gpFn Lplus Lminus a p (n.factorization p) ≤
      ∏ p ∈ n.primeFactors, (p : ℝ) := by
    refine Finset.prod_le_prod (fun p _ => gpFn_nonneg ha0 p _) fun p hp => ?_
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    exact (gpFn_le_two ha2 p _).trans h2
  have h2 : (∏ p ∈ n.primeFactors, p) ≤ n := by
    have hdvd : (∏ p ∈ n.primeFactors, p) ∣ n := Nat.prod_primeFactors_dvd n
    exact Nat.le_of_dvd (by omega) hdvd
  exact h1.trans (by rw [← Nat.cast_prod]; exact_mod_cast h2)

private lemma mult_sum_upper {Lplus Lminus : Finset ℕ} (_hdisj : Disjoint Lplus Lminus)
    {a : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2) {x : ℝ} (hx : 4 ≤ x) :
    let N := ⌊x⌋₊
    let P := (Finset.Icc 1 N).filter Nat.Prime
    ∑ n ∈ Finset.Icc 1 N, gFn Lplus Lminus a n ≤
      (220 * x / Real.log x) *
        Real.exp (2 + a * (∑ p ∈ P ∩ Lplus, (1 : ℝ) / (p : ℝ)) +
          ∑ p ∈ P \ (Lplus ∪ Lminus), (1 : ℝ) / (p : ℝ)) := by
  intro N P
  have ha0 : 0 ≤ a := by linarith
  have hN1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hN_le : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  -- Step 1: ∑_{n ≤ N} g(n) log n ≤ 72 * x * ∑_{m ≤ N} g(m) / m
  have hlog_sum : ∑ n ∈ Finset.Icc 1 N, gFn Lplus Lminus a n * Real.log (n : ℝ) ≤
      72 * x * ∑ m ∈ Finset.Icc 1 N, gFn Lplus Lminus a m / (m : ℝ) := by
    have hlog_expand : ∀ n ∈ Finset.Icc 1 N,
        gFn Lplus Lminus a n * Real.log (n : ℝ) =
          ∑ p ∈ n.primeFactors, gFn Lplus Lminus a n * ((n.factorization p : ℝ) * Real.log (p : ℝ)) := by
      intro n hn
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      have hfac := Nat.prod_factorization_pow_eq_self hn0
      have hlogn : Real.log (n : ℝ) = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
        conv_lhs => rw [← hfac]
        rw [Finsupp.prod, Nat.support_factorization n, Nat.cast_prod, Real.log_prod]
        · refine Finset.sum_congr rfl fun p _ => by rw [Nat.cast_pow, Real.log_pow]
        · intro p hp; exact Nat.cast_ne_zero (R := ℝ).mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
      rw [hlogn, Finset.mul_sum]
    have hsig : ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ n.primeFactors,
          gFn Lplus Lminus a n * ((n.factorization p : ℝ) * Real.log (p : ℝ)) =
        ∑ np ∈ (Finset.Icc 1 N).sigma (fun n => n.primeFactors),
          gFn Lplus Lminus a np.1 * ((np.1.factorization np.2 : ℝ) * Real.log (np.2 : ℝ)) :=
      Finset.sum_sigma' (Finset.Icc 1 N) (fun n => n.primeFactors)
        (fun n p => gFn Lplus Lminus a n * ((n.factorization p : ℝ) * Real.log (p : ℝ)))
    rw [Finset.sum_congr rfl hlog_expand, hsig]
    let dom := (Finset.Icc 1 N).sigma (fun n => n.primeFactors)
    let cod := (Finset.Icc 1 N).sigma fun m =>
      ((Finset.Icc 1 (N / m)).filter Nat.Prime).sigma fun p =>
        (Finset.Icc 1 (Nat.log 2 (N / m))).filter fun e => p ^ e ≤ N / m
    let φ : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, Σ _ : ℕ, ℕ) := fun np =>
      ⟨np.1 / np.2 ^ (np.1.factorization np.2), ⟨np.2, np.1.factorization np.2⟩⟩
    have hφ_mem : ∀ np ∈ dom, φ np ∈ cod := by
      intro ⟨n, p⟩ hnp
      rw [Finset.mem_sigma] at hnp
      have hn_pos : 0 < n := (Finset.mem_Icc.mp hnp.1).1
      have hn_le : n ≤ N := (Finset.mem_Icc.mp hnp.1).2
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hnp.2
      set e := n.factorization p
      have he_pos : 1 ≤ e := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hnp.2))
      have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
      set m := n / p ^ e
      have hmul : p ^ e * m = n := Nat.mul_div_cancel' hpe_dvd
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; omega
      have hm_le : m ≤ N := (Nat.div_le_self n _).trans hn_le
      have hpe_le : p ^ e ≤ N / m := (Nat.le_div_iff_mul_le hm_pos).mpr (hmul.le.trans hn_le)
      have hp_le : p ≤ N / m := (le_self_pow₀ hpp.pos (by omega : e ≠ 0)).trans hpe_le
      have he_le : e ≤ Nat.log 2 (N / m) := by
        have h2e : 2 ^ e ≤ N / m := (Nat.pow_le_pow_left hpp.two_le e).trans hpe_le
        exact Nat.le_log_of_pow_le (by norm_num) h2e
      simp only [cod, φ, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hm_pos, hm_le⟩, ⟨⟨hpp.pos, hp_le⟩, hpp⟩, ⟨he_pos, he_le⟩, hpe_le⟩
    have hφ_inj : ∀ x₁ ∈ dom, ∀ x₂ ∈ dom, φ x₁ = φ x₂ → x₁ = x₂ := by
      intro ⟨n₁, p₁⟩ h1 ⟨n₂, p₂⟩ h2 hEq
      simp only [φ, Sigma.mk.inj_iff] at hEq
      have hp_eq : p₁ = p₂ := by
        have := eq_of_heq hEq.2
        exact (Sigma.mk.inj_iff.mp this).1
      subst hp_eq
      have he_eq : n₁.factorization p₁ = n₂.factorization p₁ := by
        have := eq_of_heq hEq.2
        exact eq_of_heq (Sigma.mk.inj_iff.mp this).2
      have hm_eq : n₁ / p₁ ^ (n₁.factorization p₁) = n₂ / p₁ ^ (n₂.factorization p₁) := hEq.1
      have h1_mul : p₁ ^ (n₁.factorization p₁) * (n₁ / p₁ ^ (n₁.factorization p₁)) = n₁ :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd n₁ p₁)
      have h2_mul : p₁ ^ (n₂.factorization p₁) * (n₂ / p₁ ^ (n₂.factorization p₁)) = n₂ :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd n₂ p₁)
      have hn_eq : n₁ = n₂ := by rw [← h1_mul, ← h2_mul, hm_eq, he_eq]
      subst hn_eq; rfl
    let F : (Σ _ : ℕ, Σ _ : ℕ, ℕ) → ℝ := fun mpe =>
      2 * gFn Lplus Lminus a mpe.1 * ((mpe.2.2 : ℝ) * Real.log (mpe.2.1 : ℝ))
    have hF_nn : ∀ t ∈ cod, 0 ≤ F t := by
      intro ⟨m, p, e⟩ ht
      simp only [cod, Finset.mem_sigma, Finset.mem_filter] at ht
      have hpp : p.Prime := ht.2.1.2
      exact mul_nonneg (mul_nonneg (by norm_num) (gFn_nonneg ha0 m))
        (mul_nonneg (Nat.cast_nonneg e) (Real.log_nonneg (by exact_mod_cast hpp.one_le)))
    have hterm_le : ∀ np ∈ dom,
        gFn Lplus Lminus a np.1 * ((np.1.factorization np.2 : ℝ) * Real.log (np.2 : ℝ)) ≤ F (φ np) := by
      intro ⟨n, p⟩ hnp
      rw [Finset.mem_sigma] at hnp
      have hn_pos : 0 < n := (Finset.mem_Icc.mp hnp.1).1
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hnp.2
      set e := n.factorization p
      have he_pos : 1 ≤ e := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hnp.2))
      set m := n / p ^ e
      have hmul : p ^ e * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; omega
      have hndvd : ¬ p ∣ m := Nat.not_dvd_ordCompl hpp hn_pos.ne'
      have hcop : (p ^ e).Coprime m := (hpp.coprime_iff_not_dvd.mpr hndvd).pow_left e
      have hg_eq : gFn Lplus Lminus a n = gpFn Lplus Lminus a p e * gFn Lplus Lminus a m := by
        rw [← hmul, gFn_mul_coprime (pow_ne_zero e hpp.ne_zero) hm_pos.ne' hcop, gFn_prime_pow hpp he_pos]
      dsimp only [F, φ]
      rw [hg_eq]
      have hlog_nn : 0 ≤ (e : ℝ) * Real.log (p : ℝ) :=
        mul_nonneg (Nat.cast_nonneg e) (Real.log_nonneg (by exact_mod_cast hpp.one_le))
      have hgp2 : gpFn Lplus Lminus a p e ≤ 2 := gpFn_le_two ha2 p e
      have hgm_nn : 0 ≤ gFn Lplus Lminus a m := gFn_nonneg ha0 m
      change gpFn Lplus Lminus a p e * gFn Lplus Lminus a m * ((e : ℝ) * Real.log (p : ℝ)) ≤
        2 * gFn Lplus Lminus a m * ((e : ℝ) * Real.log (p : ℝ))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgp2 hgm_nn) hlog_nn
    calc ∑ np ∈ dom, gFn Lplus Lminus a np.1 * ((np.1.factorization np.2 : ℝ) * Real.log (np.2 : ℝ))
        ≤ ∑ np ∈ dom, F (φ np) := Finset.sum_le_sum hterm_le
      _ = ∑ t ∈ dom.image φ, F t := (Finset.sum_image hφ_inj).symm
      _ ≤ ∑ t ∈ cod, F t := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr hφ_mem) fun t ht _ => hF_nn t ht
      _ = ∑ m ∈ Finset.Icc 1 N, (2 * gFn Lplus Lminus a m) *
            (∑ p ∈ (Finset.Icc 1 (N / m)).filter Nat.Prime,
              ∑ e ∈ (Finset.Icc 1 (Nat.log 2 (N / m))).filter (fun e => p ^ e ≤ N / m),
                (e : ℝ) * Real.log (p : ℝ)) := by
            simp only [cod, F, Finset.sum_sigma, Finset.mul_sum]
      _ ≤ ∑ m ∈ Finset.Icc 1 N, (2 * gFn Lplus Lminus a m) * (36 * (x / (m : ℝ))) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm_pos : 0 < m := (Finset.mem_Icc.mp hm).1
            have hm_le : m ≤ N := (Finset.mem_Icc.mp hm).2
            have hxm_ge : 1 ≤ x / (m : ℝ) := (one_le_div (by positivity)).mpr ((Nat.cast_le.mpr hm_le).trans hN_le)
            have hfl_eq : ⌊x / (m : ℝ)⌋₊ = N / m := by
              refine (Nat.floor_eq_iff (by positivity)).mpr ⟨?_, ?_⟩
              · have hle : ((N / m : ℕ) : ℝ) * (m : ℝ) ≤ (N : ℝ) := by
                  exact_mod_cast Nat.div_mul_le_self N m
                rw [le_div_iff₀ (by positivity)]; exact hle.trans hN_le
              · rw [div_lt_iff₀ (by positivity)]
                have hlt : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
                have hmul : N + 1 ≤ (N / m + 1) * m := by
                  have h1 := Nat.lt_div_mul_add hm_pos (a := N)
                  rw [add_mul, one_mul]; omega
                have hmulR : (N : ℝ) + 1 ≤ (((N / m : ℕ) : ℝ) + 1) * (m : ℝ) := by exact_mod_cast hmul
                linarith only [hlt, hmulR]
            have hbd := primePow_log_sum_le hxm_ge
            rw [hfl_eq] at hbd
            exact mul_le_mul_of_nonneg_left hbd (mul_nonneg (by norm_num) (gFn_nonneg ha0 m))
      _ = 72 * x * ∑ m ∈ Finset.Icc 1 N, gFn Lplus Lminus a m / (m : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
  -- Step 2: Split ∑_{n ≤ N} g(n) at M = ⌊x^(1/3)⌋₊
  have hsum_le_inv : ∑ n ∈ Finset.Icc 1 N, gFn Lplus Lminus a n ≤
      (220 * x / Real.log x) * ∑ m ∈ Finset.Icc 1 N, gFn Lplus Lminus a m / (m : ℝ) := by
    set M := ⌊x ^ (1 / 3 : ℝ)⌋₊
    set S_lo := (Finset.Icc 1 N).filter (fun n => n ≤ M)
    set S_hi := (Finset.Icc 1 N).filter (fun n => ¬ n ≤ M)
    have hpart : ∑ n ∈ Finset.Icc 1 N, gFn Lplus Lminus a n =
        (∑ n ∈ S_lo, gFn Lplus Lminus a n) + ∑ n ∈ S_hi, gFn Lplus Lminus a n :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hlo : ∑ n ∈ S_lo, gFn Lplus Lminus a n ≤ 3 * x / Real.log x := by
      have hcard : (S_lo.card : ℝ) ≤ x ^ (1 / 3 : ℝ) := by
        have hsub : S_lo ⊆ Finset.Icc 1 M := fun n hn =>
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1, (Finset.mem_filter.mp hn).2⟩
        have h1 := Finset.card_le_card hsub
        rw [Nat.card_Icc] at h1
        exact (by exact_mod_cast (by omega : S_lo.card ≤ M) : (S_lo.card : ℝ) ≤ (M : ℝ)).trans
          (Nat.floor_le (Real.rpow_nonneg (by linarith) _))
      have hterm : ∀ n ∈ S_lo, gFn Lplus Lminus a n ≤ x ^ (1 / 3 : ℝ) := fun n hn =>
        (gFn_le_self ha0 ha2 (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1).trans
          ((Nat.cast_le.mpr (Finset.mem_filter.mp hn).2).trans (Nat.floor_le (Real.rpow_nonneg (by linarith) _)))
      have hlog3 : Real.log x ≤ 3 * x ^ (1 / 3 : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < x) (1 / 3 : ℝ))
        rw [Real.log_rpow (by linarith)] at h1; linarith
      have hcube : (x ^ (1 / 3 : ℝ)) ^ 2 * x ^ (1 / 3 : ℝ) = x := by
        rw [← pow_succ, ← Real.rpow_natCast (x ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul (by linarith)]
        norm_num
      calc ∑ n ∈ S_lo, gFn Lplus Lminus a n
          ≤ ∑ _n ∈ S_lo, x ^ (1 / 3 : ℝ) := Finset.sum_le_sum hterm
        _ = (S_lo.card : ℝ) * x ^ (1 / 3 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ x ^ (1 / 3 : ℝ) * x ^ (1 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (by linarith) _)
        _ ≤ 3 * x / Real.log x := by
            rw [le_div_iff₀ hlogx_pos]
            have h1 : (x ^ (1 / 3 : ℝ) * x ^ (1 / 3 : ℝ)) * Real.log x ≤
                (x ^ (1 / 3 : ℝ) * x ^ (1 / 3 : ℝ)) * (3 * x ^ (1 / 3 : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog3 (by positivity)
            nlinarith [h1, hcube]
    have hhi : ∑ n ∈ S_hi, gFn Lplus Lminus a n ≤
        (216 * x / Real.log x) * ∑ m ∈ Finset.Icc 1 N, gFn Lplus Lminus a m / (m : ℝ) := by
      have hterm : ∀ n ∈ S_hi, (Real.log x / 3) * gFn Lplus Lminus a n ≤
          gFn Lplus Lminus a n * Real.log (n : ℝ) := by
        intro n hn
        have hgt : M < n := Nat.lt_of_not_ge (Finset.mem_filter.mp hn).2
        have hgtR : x ^ (1 / 3 : ℝ) < (n : ℝ) := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hgt)
        have hlog_ge : Real.log x / 3 ≤ Real.log (n : ℝ) := by
          have h1 := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hgtR.le
          rw [Real.log_rpow (by linarith)] at h1; linarith
        nlinarith [gFn_nonneg (Lplus := Lplus) (Lminus := Lminus) ha0 n]
      have h1 : (Real.log x / 3) * ∑ n ∈ S_hi, gFn Lplus Lminus a n ≤
          ∑ n ∈ Finset.Icc 1 N, gFn Lplus Lminus a n * Real.log (n : ℝ) := by
        calc (Real.log x / 3) * ∑ n ∈ S_hi, gFn Lplus Lminus a n
            = ∑ n ∈ S_hi, (Real.log x / 3) * gFn Lplus Lminus a n := Finset.mul_sum _ _ _
          _ ≤ ∑ n ∈ S_hi, gFn Lplus Lminus a n * Real.log (n : ℝ) := Finset.sum_le_sum hterm
          _ ≤ ∑ n ∈ Finset.Icc 1 N, gFn Lplus Lminus a n * Real.log (n : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n hn _ =>
                mul_nonneg (gFn_nonneg ha0 n) (Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp hn).1))
      have h2 := h1.trans hlog_sum
      have h3 : (∑ n ∈ S_hi, gFn Lplus Lminus a n) * Real.log x ≤
          216 * x * ∑ m ∈ Finset.Icc 1 N, gFn Lplus Lminus a m / (m : ℝ) := by linarith
      calc ∑ n ∈ S_hi, gFn Lplus Lminus a n
          ≤ (216 * x * ∑ m ∈ Finset.Icc 1 N, gFn Lplus Lminus a m / (m : ℝ)) / Real.log x :=
            (le_div_iff₀ hlogx_pos).mpr h3
        _ = (216 * x / Real.log x) * ∑ m ∈ Finset.Icc 1 N, gFn Lplus Lminus a m / (m : ℝ) := by ring
    have hsum_ge_one : (1 : ℝ) ≤ ∑ m ∈ Finset.Icc 1 N, gFn Lplus Lminus a m / (m : ℝ) := by
      have h1mem : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩
      have hge := Finset.single_le_sum (f := fun m => gFn Lplus Lminus a m / (m : ℝ))
        (fun m _ => div_nonneg (gFn_nonneg (Lplus := Lplus) (Lminus := Lminus) ha0 m) (Nat.cast_nonneg m)) h1mem
      simpa [gFn_one] using hge
    rw [hpart]
    have hcoeff : 3 * x / Real.log x ≤ (4 * x / Real.log x) * ∑ m ∈ Finset.Icc 1 N, gFn Lplus Lminus a m / (m : ℝ) := by
      have hxlog_nn : 0 ≤ x / Real.log x := by positivity
      rw [show 3 * x / Real.log x = 3 * (x / Real.log x) by ring,
          show 4 * x / Real.log x = 4 * (x / Real.log x) by ring]
      nlinarith
    have hsum_add : (4 * x / Real.log x) * ∑ m ∈ Finset.Icc 1 N, gFn Lplus Lminus a m / (m : ℝ) +
        (216 * x / Real.log x) * ∑ m ∈ Finset.Icc 1 N, gFn Lplus Lminus a m / (m : ℝ) =
        (220 * x / Real.log x) * ∑ m ∈ Finset.Icc 1 N, gFn Lplus Lminus a m / (m : ℝ) := by ring
    linarith
  -- Step 3: Euler product bound on ∑_{m ≤ N} g(m) / m
  have heuler : ∑ m ∈ Finset.Icc 1 N, gFn Lplus Lminus a m / (m : ℝ) ≤
      Real.exp (2 + a * (∑ p ∈ P ∩ Lplus, (1 : ℝ) / (p : ℝ)) +
        ∑ p ∈ P \ (Lplus ∪ Lminus), (1 : ℝ) / (p : ℝ)) := by
    set E := Nat.log 2 N
    let fMap : ℕ → (P → Fin (E + 1)) := fun m p =>
      if h : m.factorization p.1 < E + 1 then ⟨m.factorization p.1, h⟩ else ⟨0, Nat.zero_lt_succ E⟩
    have hf_val : ∀ m ∈ Finset.Icc 1 N, ∀ p : P, (fMap m p).val = m.factorization p.1 := by
      intro m hm ⟨p, hp⟩
      have hm_pos : 0 < m := (Finset.mem_Icc.mp hm).1
      have hm_le : m ≤ N := (Finset.mem_Icc.mp hm).2
      have hpp : p.Prime := (Finset.mem_filter.mp hp).2
      have hle : m.factorization p ≤ E := by
        have h1 : 2 ^ (m.factorization p) ≤ m :=
          (Nat.pow_le_pow_left hpp.two_le _).trans (Nat.le_of_dvd hm_pos (Nat.ordProj_dvd m p))
        exact Nat.le_log_of_pow_le (by norm_num) (h1.trans hm_le)
      dsimp only [fMap]; rw [dif_pos (by omega)]
    have hf_inj : ∀ m₁ ∈ Finset.Icc 1 N, ∀ m₂ ∈ Finset.Icc 1 N, fMap m₁ = fMap m₂ → m₁ = m₂ := by
      intro m₁ hm1 m₂ hm2 hEq
      have hm1_pos : 0 < m₁ := (Finset.mem_Icc.mp hm1).1
      have hm2_pos : 0 < m₂ := (Finset.mem_Icc.mp hm2).1
      have hm1_le : m₁ ≤ N := (Finset.mem_Icc.mp hm1).2
      have hm2_le : m₂ ≤ N := (Finset.mem_Icc.mp hm2).2
      rw [← Nat.prod_factorization_pow_eq_self hm1_pos.ne', ← Nat.prod_factorization_pow_eq_self hm2_pos.ne']
      have hfac_eq : m₁.factorization = m₂.factorization := by
        ext p
        by_cases hp : p.Prime ∧ p ≤ N
        · have hpP : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.1.pos, hp.2⟩, hp.1⟩
          have h1 := congrArg (fun g => (g ⟨p, hpP⟩).val) hEq
          rwa [hf_val m₁ hm1 ⟨p, hpP⟩, hf_val m₂ hm2 ⟨p, hpP⟩] at h1
        · have h01 : m₁.factorization p = 0 := by
            by_contra hne
            have hmem : p ∈ m₁.primeFactors := Nat.support_factorization m₁ ▸ Finsupp.mem_support_iff.mpr hne
            exact hp ⟨Nat.prime_of_mem_primeFactors hmem, (Nat.le_of_dvd hm1_pos (Nat.dvd_of_mem_primeFactors hmem)).trans hm1_le⟩
          have h02 : m₂.factorization p = 0 := by
            by_contra hne
            have hmem : p ∈ m₂.primeFactors := Nat.support_factorization m₂ ▸ Finsupp.mem_support_iff.mpr hne
            exact hp ⟨Nat.prime_of_mem_primeFactors hmem, (Nat.le_of_dvd hm2_pos (Nat.dvd_of_mem_primeFactors hmem)).trans hm2_le⟩
          rw [h01, h02]
      rw [hfac_eq]
    have hprod_eq : ∀ m ∈ Finset.Icc 1 N,
        gFn Lplus Lminus a m / (m : ℝ) =
          ∏ p : P, gpFn Lplus Lminus a p.1 (fMap m p).val / ((p.1 : ℝ) ^ (fMap m p).val) := by
      intro m hm
      have hm_pos : 0 < m := (Finset.mem_Icc.mp hm).1
      have hm_le : m ≤ N := (Finset.mem_Icc.mp hm).2
      have hsub : m.primeFactors ⊆ P := fun p hp =>
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos,
          (Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_primeFactors hp)).trans hm_le⟩, Nat.prime_of_mem_primeFactors hp⟩
      have h1 : ∏ p : P, gpFn Lplus Lminus a p.1 (fMap m p).val / ((p.1 : ℝ) ^ (fMap m p).val) =
          ∏ p ∈ P, gpFn Lplus Lminus a p (m.factorization p) / ((p : ℝ) ^ (m.factorization p)) := by
        rw [← Finset.prod_coe_sort P]
        refine Finset.prod_congr rfl fun p _ => by rw [hf_val m hm p]
      rw [h1]
      have h2 : ∏ p ∈ P, gpFn Lplus Lminus a p (m.factorization p) / ((p : ℝ) ^ (m.factorization p)) =
          ∏ p ∈ m.primeFactors, gpFn Lplus Lminus a p (m.factorization p) / ((p : ℝ) ^ (m.factorization p)) := by
        symm
        refine Finset.prod_subset hsub fun p _ hpnot => ?_
        have h0 : m.factorization p = 0 := Finsupp.notMem_support_iff.mp (Nat.support_factorization m ▸ hpnot)
        simp [h0, gpFn]
      rw [h2, Finset.prod_div_distrib]
      congr 1
      · unfold gFn; rw [if_neg hm_pos.ne']
      · conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm_pos.ne']
        rw [Finsupp.prod, Nat.support_factorization m, Nat.cast_prod]
        refine Finset.prod_congr rfl fun p _ => by rw [Nat.cast_pow]
    have hsum_le_prod : ∑ m ∈ Finset.Icc 1 N, gFn Lplus Lminus a m / (m : ℝ) ≤
        ∏ p ∈ P, (1 + ∑ e ∈ Finset.Icc 1 E, gpFn Lplus Lminus a p e / (p : ℝ) ^ e) := by
      have h1 : ∑ m ∈ Finset.Icc 1 N, gFn Lplus Lminus a m / (m : ℝ) ≤
          ∑ f : P → Fin (E + 1), ∏ p : P, gpFn Lplus Lminus a p.1 (f p).val / ((p.1 : ℝ) ^ (f p).val) := by
        rw [Finset.sum_congr rfl hprod_eq,
            ← Finset.sum_image (f := fun f : P → Fin (E + 1) => ∏ p : P, gpFn Lplus Lminus a p.1 (f p).val / ((p.1 : ℝ) ^ (f p).val)) hf_inj]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun f _ _ =>
          Finset.prod_nonneg fun p _ => div_nonneg (gpFn_nonneg ha0 _ _) (pow_nonneg (Nat.cast_nonneg _) _)
      have hprod_sum : (∏ p : P, ∑ e : Fin (E + 1), gpFn Lplus Lminus a p.1 e.val / ((p.1 : ℝ) ^ e.val)) =
          ∑ f : P → Fin (E + 1), ∏ p : P, gpFn Lplus Lminus a p.1 (f p).val / ((p.1 : ℝ) ^ (f p).val) :=
        Fintype.prod_sum (fun (p : P) (e : Fin (E + 1)) => gpFn Lplus Lminus a p.1 e.val / ((p.1 : ℝ) ^ e.val))
      rw [← hprod_sum] at h1
      have hcoe : (∏ p : P, ∑ e : Fin (E + 1), gpFn Lplus Lminus a p.1 e.val / ((p.1 : ℝ) ^ e.val)) =
          ∏ p ∈ P, ∑ e : Fin (E + 1), gpFn Lplus Lminus a p e.val / ((p : ℝ) ^ e.val) :=
        Finset.prod_coe_sort P (fun p => ∑ e : Fin (E + 1), gpFn Lplus Lminus a p e.val / ((p : ℝ) ^ e.val))
      rw [hcoe] at h1
      refine h1.trans (le_of_eq (Finset.prod_congr rfl fun p _ => ?_))
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, div_one, gpFn, ↓reduceIte]
      congr 1
      refine Finset.sum_bij (fun (e : Fin E) _ => e.val + 1)
        (fun e _ => Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun e₁ _ e₂ _ h => Fin.ext (by omega))
        (fun k hk => ⟨⟨k - 1, by have := Finset.mem_Icc.mp hk; omega⟩, Finset.mem_univ _, by dsimp only; have := Finset.mem_Icc.mp hk; omega⟩)
        (fun e _ => by simp)
    -- Bound each prime Euler factor by exp(...)
    have hgeom : ∀ (p : ℕ), 2 ≤ p →
        ∑ e ∈ Finset.Icc 1 E, (1 : ℝ) / ((p : ℝ) ^ e) ≤ 1 / ((p : ℝ) - 1) := by
      intro p hp2
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      have hsum_eq : ∑ e ∈ Finset.Icc 1 E, (1 : ℝ) / ((p : ℝ) ^ e) =
          (p : ℝ)⁻¹ * ∑ k ∈ Finset.range E, ((p : ℝ)⁻¹) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun e _ => e - 1)
          (fun e he => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp he; omega))
          (fun e₁ h1 e₂ h2 h => by have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)
          (fun k hk => ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩)
          (fun e he => by
            have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
            rw [← pow_succ', show e - 1 + 1 = e by omega, one_div, inv_pow])
      rw [hsum_eq, geom_sum_eq (ne_of_lt (inv_lt_one_of_one_lt₀ (by linarith)))]
      have hnum : (1 : ℝ) - (p : ℝ)⁻¹ ^ E ≤ 1 := by
        have : 0 ≤ (p : ℝ)⁻¹ ^ E := pow_nonneg (by positivity) E
        linarith
      have h1 : (p : ℝ)⁻¹ * (((p : ℝ)⁻¹ ^ E - 1) / ((p : ℝ)⁻¹ - 1)) =
          (1 - (p : ℝ)⁻¹ ^ E) / ((p : ℝ) - 1) := by
        have hp_ne : (p : ℝ) ≠ 0 := by linarith
        have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
        have h1mp : (1 : ℝ) - (p : ℝ) ≠ 0 := by linarith
        have hinv_sub : (p : ℝ)⁻¹ - 1 = (1 - (p : ℝ)) / (p : ℝ) := by field_simp [hp_ne]
        rw [hinv_sub]
        field_simp [hp_ne, hpm1, h1mp]; ring
      rw [h1]
      exact div_le_div_of_nonneg_right hnum (by linarith)
    have hgeom2 : ∀ (p : ℕ), 2 ≤ p →
        ∑ e ∈ Finset.Icc 2 E, (1 : ℝ) / ((p : ℝ) ^ e) ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      intro p hp2
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      have h1 : ∑ e ∈ Finset.Icc 2 E, (1 : ℝ) / ((p : ℝ) ^ e) ≤
          (1 / (p : ℝ)) * ∑ e ∈ Finset.Icc 1 E, (1 : ℝ) / ((p : ℝ) ^ e) := by
        rw [Finset.mul_sum]
        have hbij : ∑ e ∈ Finset.Icc 2 E, (1 : ℝ) / ((p : ℝ) ^ e) =
            ∑ k ∈ Finset.Icc 1 (E - 1), (1 / (p : ℝ)) * (1 / ((p : ℝ) ^ k)) := by
          refine Finset.sum_bij (fun e _ => e - 1)
            (fun e he => Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp he; omega))
            (fun e₁ h1 e₂ h2 h => by have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)
            (fun k hk => ⟨k + 1, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hk; omega), by omega⟩)
            (fun e he => by
              have he2 : 2 ≤ e := (Finset.mem_Icc.mp he).1
              rw [one_div_mul_one_div, ← pow_succ', show e - 1 + 1 = e by omega])
        rw [hbij]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl (Nat.sub_le E 1))
          fun k _ _ => by positivity
      calc ∑ e ∈ Finset.Icc 2 E, (1 : ℝ) / ((p : ℝ) ^ e)
          ≤ (1 / (p : ℝ)) * (1 / ((p : ℝ) - 1)) := h1.trans (mul_le_mul_of_nonneg_left (hgeom p hp2) (by positivity))
        _ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := one_div_mul_one_div _ _
    let expTerm : ℕ → ℝ := fun p =>
      (if p ∈ Lplus then a / (p : ℝ) else if p ∈ Lminus then 0 else 1 / (p : ℝ)) +
        2 / ((p : ℝ) * ((p : ℝ) - 1))
    have hfac_exp : ∀ p ∈ P,
        1 + ∑ e ∈ Finset.Icc 1 E, gpFn Lplus Lminus a p e / (p : ℝ) ^ e ≤ Real.exp (expTerm p) := by
      intro p hp
      have hpp : p.Prime := (Finset.mem_filter.mp hp).2
      have hp2 : 2 ≤ p := hpp.two_le
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      have hsplit_inv : (1 : ℝ) / ((p : ℝ) - 1) = 1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0)]; ring
      have hle_exp : ∑ e ∈ Finset.Icc 1 E, gpFn Lplus Lminus a p e / (p : ℝ) ^ e ≤ expTerm p := by
        dsimp only [expTerm]
        by_cases hlp : p ∈ Lplus
        · rw [if_pos hlp]
          have h1 : ∑ e ∈ Finset.Icc 1 E, gpFn Lplus Lminus a p e / (p : ℝ) ^ e =
              a * ∑ e ∈ Finset.Icc 1 E, (1 : ℝ) / (p : ℝ) ^ e := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e he => ?_
            have he0 : e ≠ 0 := by have := (Finset.mem_Icc.mp he).1; omega
            simp only [gpFn, he0, ↓reduceIte, hlp]; ring
          rw [h1]
          have hg := mul_le_mul_of_nonneg_left (hgeom p hp2) ha0
          rw [hsplit_inv, mul_add, mul_one_div] at hg
          have h2 : a * (1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 2 / ((p : ℝ) * ((p : ℝ) - 1)) := by
            rw [mul_one_div]; exact div_le_div_of_nonneg_right ha2 (by nlinarith)
          linarith
        · rw [if_neg hlp]
          by_cases hlm : p ∈ Lminus
          · rw [if_pos hlm, zero_add]
            have h1 : ∑ e ∈ Finset.Icc 1 E, gpFn Lplus Lminus a p e / (p : ℝ) ^ e ≤
                ∑ e ∈ Finset.Icc 2 E, (1 : ℝ) / (p : ℝ) ^ e := by
              by_cases hE0 : E = 0
              · simp [hE0]
              · have h1m : 1 ∈ Finset.Icc 1 E := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
                have hzero1 : gpFn Lplus Lminus a p 1 / (p : ℝ) ^ 1 = 0 := by
                  simp [gpFn, hlp, hlm, odd_one]
                have hset : (Finset.Icc 1 E).erase 1 = Finset.Icc 2 E := by
                  ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
                rw [← Finset.add_sum_erase _ _ h1m, hzero1, zero_add, hset]
                refine Finset.sum_le_sum fun e _ => ?_
                have hgp1 : gpFn Lplus Lminus a p e ≤ 1 := by
                  unfold gpFn; split_ifs <;> linarith
                exact div_le_div_of_nonneg_right hgp1 (pow_nonneg (by positivity) e)
            have hg2 := hgeom2 p hp2
            have hnn : 0 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := div_nonneg (by norm_num) (by nlinarith)
            have h2div : 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 2 / ((p : ℝ) * ((p : ℝ) - 1)) :=
              div_le_div_of_nonneg_right (by norm_num) (by nlinarith)
            linarith
          · rw [if_neg hlm]
            have h1 : ∑ e ∈ Finset.Icc 1 E, gpFn Lplus Lminus a p e / (p : ℝ) ^ e =
                ∑ e ∈ Finset.Icc 1 E, (1 : ℝ) / (p : ℝ) ^ e := by
              refine Finset.sum_congr rfl fun e he => ?_
              have he0 : e ≠ 0 := by have := (Finset.mem_Icc.mp he).1; omega
              simp [gpFn, he0, hlp, hlm]
            rw [h1]
            have hg := hgeom p hp2
            rw [hsplit_inv] at hg
            have h2div : 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 2 / ((p : ℝ) * ((p : ℝ) - 1)) :=
              div_le_div_of_nonneg_right (by norm_num) (by nlinarith)
            linarith
      calc 1 + ∑ e ∈ Finset.Icc 1 E, gpFn Lplus Lminus a p e / (p : ℝ) ^ e
          ≤ expTerm p + 1 := by linarith
        _ ≤ Real.exp (expTerm p) := Real.add_one_le_exp _
    have hsum_expTerm : ∑ p ∈ P, expTerm p ≤
        2 + a * (∑ p ∈ P ∩ Lplus, (1 : ℝ) / (p : ℝ)) +
          ∑ p ∈ P \ (Lplus ∪ Lminus), (1 : ℝ) / (p : ℝ) := by
      simp only [expTerm, Finset.sum_add_distrib]
      have htele_bd : ∑ p ∈ P, (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 2 := by
        have hP_sub : P ⊆ Finset.Icc 2 N := fun p hp =>
          Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hp).2.two_le, (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩
        have hsum_tele : ∀ M : ℕ, ∑ k ∈ Finset.Icc 2 M, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 1 := by
          intro M
          induction M with
          | zero => simp
          | succ m ih =>
            by_cases hm : m < 1
            · have : m = 0 := by omega
              subst this; simp
            · have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
                ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
              have hnot : m + 1 ∉ Finset.Icc 2 m := by simp
              have hexact : ∀ K : ℕ, 1 ≤ K →
                  ∑ k ∈ Finset.Icc 2 K, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) = 1 - 1 / (K : ℝ) := by
                intro K hK
                induction K with
                | zero => omega
                | succ j ihj =>
                  by_cases hj : j = 0
                  · subst hj; simp
                  · have hI : Finset.Icc 2 (j + 1) = insert (j + 1) (Finset.Icc 2 j) := by
                      ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
                    have hn : j + 1 ∉ Finset.Icc 2 j := by simp
                    rw [hI, Finset.sum_insert hn, ihj (by omega)]
                    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
                    push_cast; field_simp [hj_pos.ne', (by linarith : (j : ℝ) + 1 ≠ 0)]; ring
              rw [hexact (m + 1) (by omega)]
              have : 0 ≤ (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by positivity
              linarith
        calc ∑ p ∈ P, (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
            = 2 * ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
          _ ≤ 2 * ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun k hk _ => by
                  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
                  exact div_nonneg (by norm_num) (by nlinarith)) (by norm_num)
          _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left (hsum_tele N) (by norm_num)
          _ = 2 := by ring
      have hmain_eq : ∑ p ∈ P, (if p ∈ Lplus then a / (p : ℝ) else if p ∈ Lminus then 0 else 1 / (p : ℝ)) =
          a * (∑ p ∈ P ∩ Lplus, (1 : ℝ) / (p : ℝ)) +
            ∑ p ∈ P \ (Lplus ∪ Lminus), (1 : ℝ) / (p : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not P (fun p => p ∈ Lplus)]
        have h1 : ∑ p ∈ P.filter (fun p => p ∈ Lplus), (if p ∈ Lplus then a / (p : ℝ) else if p ∈ Lminus then 0 else 1 / (p : ℝ)) =
            a * ∑ p ∈ P ∩ Lplus, (1 : ℝ) / (p : ℝ) := by
          have hset : P.filter (fun p => p ∈ Lplus) = P ∩ Lplus := by ext p; simp
          rw [hset, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p hp => by
            rw [if_pos (Finset.mem_inter.mp hp).2]; ring
        have h2 : ∑ p ∈ P.filter (fun p => ¬ p ∈ Lplus), (if p ∈ Lplus then a / (p : ℝ) else if p ∈ Lminus then 0 else 1 / (p : ℝ)) =
            ∑ p ∈ P \ (Lplus ∪ Lminus), (1 : ℝ) / (p : ℝ) := by
          rw [← Finset.sum_filter_add_sum_filter_not _ (fun p => p ∈ Lminus)]
          have h2a : ∑ p ∈ (P.filter (fun p => ¬ p ∈ Lplus)).filter (fun p => p ∈ Lminus),
              (if p ∈ Lplus then a / (p : ℝ) else if p ∈ Lminus then 0 else 1 / (p : ℝ)) = 0 :=
            Finset.sum_eq_zero fun p hp => by
              have h := Finset.mem_filter.mp hp
              rw [if_neg (Finset.mem_filter.mp h.1).2, if_pos h.2]
          have h2b_set : (P.filter (fun p => ¬ p ∈ Lplus)).filter (fun p => ¬ p ∈ Lminus) = P \ (Lplus ∪ Lminus) := by
            ext p; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union]; tauto
          rw [h2a, zero_add, h2b_set]
          refine Finset.sum_congr rfl fun p hp => by
            have h := Finset.mem_sdiff.mp hp
            have hnp : p ∉ Lplus := fun h1 => h.2 (Finset.mem_union_left _ h1)
            have hnm : p ∉ Lminus := fun h1 => h.2 (Finset.mem_union_right _ h1)
            rw [if_neg hnp, if_neg hnm]
        rw [h1, h2]
      linarith
    calc ∑ m ∈ Finset.Icc 1 N, gFn Lplus Lminus a m / (m : ℝ)
        ≤ ∏ p ∈ P, (1 + ∑ e ∈ Finset.Icc 1 E, gpFn Lplus Lminus a p e / (p : ℝ) ^ e) := hsum_le_prod
      _ ≤ ∏ p ∈ P, Real.exp (expTerm p) :=
          Finset.prod_le_prod (fun p _ => by
            have : 0 ≤ ∑ e ∈ Finset.Icc 1 E, gpFn Lplus Lminus a p e / (p : ℝ) ^ e :=
              Finset.sum_nonneg fun e _ => div_nonneg (gpFn_nonneg ha0 _ _) (pow_nonneg (Nat.cast_nonneg _) _)
            linarith) hfac_exp
      _ = Real.exp (∑ p ∈ P, expTerm p) := (Real.exp_sum P expTerm).symm
      _ ≤ Real.exp (2 + a * (∑ p ∈ P ∩ Lplus, (1 : ℝ) / (p : ℝ)) +
            ∑ p ∈ P \ (Lplus ∪ Lminus), (1 : ℝ) / (p : ℝ)) := Real.exp_le_exp.mpr hsum_expTerm
  exact hsum_le_inv.trans (mul_le_mul_of_nonneg_left heuler (by positivity))

/- ### 3. Divisor & prime-factor reciprocal bounds -/

private lemma sum_inv_primeFactors_le (I : PartDInputs) {D : ℕ} (hD : 2 ≤ D) :
    ∑ p ∈ D.primeFactors, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log (D : ℝ) + 2) + 5 := by
  set K : ℕ := ⌊Real.log (D : ℝ)⌋₊ + 2
  have hK_ge : 2 ≤ K := by omega
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have hlogD_nn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D))
  rw [← Finset.sum_filter_add_sum_filter_not D.primeFactors (fun p => p ≤ K)]
  have h1 : ∑ p ∈ D.primeFactors.filter (fun p => p ≤ K), (1 : ℝ) / (p : ℝ) ≤
      1 + Real.log (Real.log (D : ℝ) + 2) := by
    have hsub : D.primeFactors.filter (fun p => p ≤ K) ⊆ Finset.Icc 1 K := fun p hp =>
      Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos,
        (Finset.mem_filter.mp hp).2⟩
    have hK_le : (K : ℝ) ≤ Real.log (D : ℝ) + 2 := by
      dsimp only [K]; push_cast; linarith [Nat.floor_le hlogD_nn]
    calc ∑ p ∈ D.primeFactors.filter (fun p => p ≤ K), (1 : ℝ) / (p : ℝ)
        ≤ ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => by positivity
      _ ≤ 1 + Real.log (K : ℝ) := I.harmonic_le_one_add_log K (by omega)
      _ ≤ 1 + Real.log (Real.log (D : ℝ) + 2) := by
          linarith [Real.log_le_log (by exact_mod_cast (by omega : 0 < K)) hK_le]
  have h2 : ∑ p ∈ D.primeFactors.filter (fun p => ¬ p ≤ K), (1 : ℝ) / (p : ℝ) ≤ 2 := by
    have hcard_le : (D.primeFactors.card : ℝ) ≤ 2 * Real.log (D : ℝ) := by
      have hpow : 2 ^ D.primeFactors.card ≤ D := by
        calc 2 ^ D.primeFactors.card = ∏ _p ∈ D.primeFactors, 2 := (Finset.prod_const _).symm
          _ ≤ ∏ p ∈ D.primeFactors, p :=
              Finset.prod_le_prod (fun _ _ => by omega) fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
          _ ≤ D := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd D)
      have hpowR : (2 : ℝ) ^ D.primeFactors.card ≤ (D : ℝ) := by exact_mod_cast hpow
      have hlog : (D.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log (D : ℝ) := by
        calc (D.primeFactors.card : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ D.primeFactors.card) :=
              (Real.log_pow 2 _).symm
          _ ≤ Real.log (D : ℝ) := Real.log_le_log (by positivity) hpowR
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
          have he1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
          nlinarith [hsq, he1, Real.exp_pos (1 / 2 : ℝ)]
        exact (Real.le_log_iff_exp_le (by norm_num)).mpr hexp
      nlinarith [Nat.cast_nonneg (α := ℝ) D.primeFactors.card]
    have hK_gt : Real.log (D : ℝ) < (K : ℝ) := by
      dsimp only [K]; push_cast; linarith [Nat.lt_floor_add_one (Real.log (D : ℝ))]
    calc ∑ p ∈ D.primeFactors.filter (fun p => ¬ p ≤ K), (1 : ℝ) / (p : ℝ)
        ≤ ∑ _p ∈ D.primeFactors.filter (fun p => ¬ p ≤ K), (1 : ℝ) / (K : ℝ) :=
          Finset.sum_le_sum fun p hp =>
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by have := (Finset.mem_filter.mp hp).2; omega : K ≤ p))
      _ = ((D.primeFactors.filter (fun p => ¬ p ≤ K)).card : ℝ) * (1 / (K : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (D.primeFactors.card : ℝ) * (1 / (K : ℝ)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) (by positivity)
      _ ≤ (2 * Real.log (D : ℝ)) / (K : ℝ) := by rw [mul_one_div]; exact div_le_div_of_nonneg_right hcard_le (by positivity)
      _ ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  linarith

private lemma divisor_card_le_two_sqrt {d : ℕ} (hd : 1 ≤ d) :
    (d.divisors.card : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := by
  set s := ⌊Real.sqrt (d : ℝ)⌋₊
  set A := d.divisors.filter (fun k => k ≤ s)
  set B := d.divisors.filter (fun k => ¬ k ≤ s)
  have hcard : d.divisors.card = A.card + B.card := (Finset.card_filter_add_card_filter_not _).symm
  have hA : A.card ≤ s := by
    have hsub : A ⊆ Finset.Icc 1 s := fun k hk =>
      Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hk).1) (by omega),
        (Finset.mem_filter.mp hk).2⟩
    have h1 := Finset.card_le_card hsub; rw [Nat.card_Icc] at h1; omega
  have hB : B.card ≤ s := by
    have hinj : B.card ≤ (Finset.Icc 1 s).card := by
      refine Finset.card_le_card_of_injOn (fun k => d / k) ?_ ?_
      · intro k hk
        have hm := Finset.mem_filter.mp hk
        have hkd : k ∣ d := Nat.dvd_of_mem_divisors hm.1
        have hk_gt : s < k := by omega
        have hk_gtR : Real.sqrt (d : ℝ) < (k : ℝ) := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hk_gt)
        have hdk_pos : 0 < d / k := Nat.div_pos (Nat.le_of_dvd (by omega) hkd) (by omega)
        have hdk_le : d / k ≤ s := by
          refine Nat.le_floor ?_
          have hmul : ((d / k : ℕ) : ℝ) * (k : ℝ) = (d : ℝ) := by exact_mod_cast Nat.div_mul_cancel hkd
          have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt (by positivity)
          nlinarith [Real.sqrt_nonneg (d : ℝ)]
        exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hdk_pos, hdk_le⟩)
      · intro k₁ h1 k₂ h2 hEq
        have hd1 : k₁ ∣ d := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp h1).1
        have hd2 : k₂ ∣ d := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp h2).1
        have hpos1 : 0 < d / k₁ := Nat.div_pos (Nat.le_of_dvd (by omega) hd1) (Nat.pos_of_dvd_of_pos hd1 (by omega))
        have hm1 : (d / k₁) * k₁ = d := Nat.div_mul_cancel hd1
        have hm2 : (d / k₂) * k₂ = d := Nat.div_mul_cancel hd2
        dsimp only at hEq
        rw [← hEq] at hm2
        exact Nat.eq_of_mul_eq_mul_left hpos1 (hm1.trans hm2.symm)
    rw [Nat.card_Icc] at hinj; omega
  have hs_le : (s : ℝ) ≤ Real.sqrt (d : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
  have hnat : (d.divisors.card : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast (by omega : d.divisors.card ≤ 2 * s)
  linarith

private lemma sum_inv_dvd_le {d₀ V : ℕ} (hd0 : 1 ≤ d₀) (_hV : 1 ≤ V) :
    ∑ vp ∈ (Finset.Icc 1 V ×ˢ Finset.Icc 1 V).filter (fun vp => d₀ ∣ vp.1 * vp.2),
        (1 : ℝ) / ((vp.1 * vp.2 : ℕ) : ℝ) ≤
      (d₀.divisors.card : ℝ) / (d₀ : ℝ) * (∑ w ∈ Finset.Icc 1 V, (1 : ℝ) / (w : ℝ)) ^ 2 := by
  let S := (Finset.Icc 1 V ×ˢ Finset.Icc 1 V).filter (fun vp => d₀ ∣ vp.1 * vp.2)
  let T := d₀.divisors ×ˢ (Finset.Icc 1 V ×ˢ Finset.Icc 1 V)
  let φ : ℕ × ℕ → ℕ × (ℕ × ℕ) := fun vp =>
    let g₁ := Nat.gcd d₀ vp.1
    (g₁, (vp.1 / g₁, vp.2 / (d₀ / g₁)))
  have hφ_mem : ∀ vp ∈ S, φ vp ∈ T := by
    intro ⟨v₁, v₂⟩ hvp
    have hm := Finset.mem_filter.mp hvp
    have hv1 := Finset.mem_Icc.mp (Finset.mem_product.mp hm.1).1
    have hv2 := Finset.mem_Icc.mp (Finset.mem_product.mp hm.1).2
    set g₁ := Nat.gcd d₀ v₁
    have hg1_pos : 0 < g₁ := Nat.gcd_pos_of_pos_left v₁ (by omega)
    have hg1_d0 : g₁ ∣ d₀ := Nat.gcd_dvd_left d₀ v₁
    have hg1_v1 : g₁ ∣ v₁ := Nat.gcd_dvd_right d₀ v₁
    set g₂ := d₀ / g₁
    have hg12 : g₁ * g₂ = d₀ := Nat.mul_div_cancel' hg1_d0
    have hg2_pos : 0 < g₂ := Nat.div_pos (Nat.le_of_dvd (by omega) hg1_d0) hg1_pos
    have hcop : g₂.Coprime (v₁ / g₁) := Nat.coprime_div_gcd_div_gcd hg1_pos
    have hg2_mul : g₂ ∣ (v₁ / g₁) * v₂ := by
      have h1 : g₁ * g₂ ∣ g₁ * ((v₁ / g₁) * v₂) := by
        rw [hg12, ← mul_assoc, Nat.mul_div_cancel' hg1_v1]; exact hm.2
      exact (Nat.mul_dvd_mul_iff_left hg1_pos).mp h1
    have hg2_v2 : g₂ ∣ v₂ := hcop.dvd_of_dvd_mul_left hg2_mul
    simp only [T, φ, Finset.mem_product, Nat.mem_divisors, Finset.mem_Icc]
    refine ⟨⟨hg1_d0, by omega⟩, ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hg1_v1) hg1_pos, (Nat.div_le_self v₁ g₁).trans hv1.2⟩,
      ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hg2_v2) hg2_pos, (Nat.div_le_self v₂ g₂).trans hv2.2⟩⟩
  have hφ_inj : ∀ x₁ ∈ S, ∀ x₂ ∈ S, φ x₁ = φ x₂ → x₁ = x₂ := by
    intro ⟨v₁, v₂⟩ h1 ⟨v₁', v₂'⟩ h2 hEq
    have hd1 := (Finset.mem_filter.mp h1).2
    have hd2 := (Finset.mem_filter.mp h2).2
    simp only [φ, Prod.mk.injEq] at hEq
    obtain ⟨hg, hw1, hw2⟩ := hEq
    have hv1_eq : v₁ = v₁' := by
      have ha : Nat.gcd d₀ v₁ * (v₁ / Nat.gcd d₀ v₁) = v₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_right d₀ v₁)
      have hb : Nat.gcd d₀ v₁' * (v₁' / Nat.gcd d₀ v₁') = v₁' := Nat.mul_div_cancel' (Nat.gcd_dvd_right d₀ v₁')
      calc v₁ = Nat.gcd d₀ v₁ * (v₁ / Nat.gcd d₀ v₁) := ha.symm
        _ = Nat.gcd d₀ v₁' * (v₁' / Nat.gcd d₀ v₁') := by rw [hw1, hg]
        _ = v₁' := hb
    have hv2_eq : v₂ = v₂' := by
      have hg_pos : 0 < Nat.gcd d₀ v₁ := Nat.gcd_pos_of_pos_left v₁ (by omega)
      have hg2_v2 : (d₀ / Nat.gcd d₀ v₁) ∣ v₂ := by
        have hcop : (d₀ / Nat.gcd d₀ v₁).Coprime (v₁ / Nat.gcd d₀ v₁) := Nat.coprime_div_gcd_div_gcd hg_pos
        have hm : Nat.gcd d₀ v₁ * (d₀ / Nat.gcd d₀ v₁) ∣ Nat.gcd d₀ v₁ * ((v₁ / Nat.gcd d₀ v₁) * v₂) := by
          rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d₀ v₁), ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right d₀ v₁)]
          exact hd1
        exact hcop.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hg_pos).mp hm)
      have hg2_v2' : (d₀ / Nat.gcd d₀ v₁') ∣ v₂' := by
        have hg_pos' : 0 < Nat.gcd d₀ v₁' := Nat.gcd_pos_of_pos_left v₁' (by omega)
        have hcop : (d₀ / Nat.gcd d₀ v₁').Coprime (v₁' / Nat.gcd d₀ v₁') := Nat.coprime_div_gcd_div_gcd hg_pos'
        have hm : Nat.gcd d₀ v₁' * (d₀ / Nat.gcd d₀ v₁') ∣ Nat.gcd d₀ v₁' * ((v₁' / Nat.gcd d₀ v₁') * v₂') := by
          rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d₀ v₁'), ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right d₀ v₁')]
          exact hd2
        exact hcop.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hg_pos').mp hm)
      have ha := Nat.mul_div_cancel' hg2_v2
      have hb := Nat.mul_div_cancel' hg2_v2'
      calc v₂ = (d₀ / Nat.gcd d₀ v₁) * (v₂ / (d₀ / Nat.gcd d₀ v₁)) := ha.symm
        _ = (d₀ / Nat.gcd d₀ v₁') * (v₂' / (d₀ / Nat.gcd d₀ v₁')) := by rw [hw2, hg]
        _ = v₂' := hb
    exact Prod.ext hv1_eq hv2_eq
  let F : ℕ × (ℕ × ℕ) → ℝ := fun t => (1 : ℝ) / (d₀ : ℝ) * ((1 : ℝ) / (t.2.1 : ℝ)) * ((1 : ℝ) / (t.2.2 : ℝ))
  have hval : ∀ vp ∈ S, (1 : ℝ) / ((vp.1 * vp.2 : ℕ) : ℝ) = F (φ vp) := by
    intro ⟨v₁, v₂⟩ hvp
    have hd := (Finset.mem_filter.mp hvp).2
    set g₁ := Nat.gcd d₀ v₁
    have hg1_pos : 0 < g₁ := Nat.gcd_pos_of_pos_left v₁ (by omega)
    have hg2_v2 : (d₀ / g₁) ∣ v₂ := by
      have hcop : (d₀ / g₁).Coprime (v₁ / g₁) := Nat.coprime_div_gcd_div_gcd hg1_pos
      have hm : g₁ * (d₀ / g₁) ∣ g₁ * ((v₁ / g₁) * v₂) := by
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d₀ v₁), ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right d₀ v₁)]
        exact hd
      exact hcop.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hg1_pos).mp hm)
    have hmul : v₁ * v₂ = d₀ * ((v₁ / g₁) * (v₂ / (d₀ / g₁))) := by
      have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right d₀ v₁)
      have h2 := Nat.mul_div_cancel' hg2_v2
      have h3 := Nat.mul_div_cancel' (Nat.gcd_dvd_left d₀ v₁)
      calc v₁ * v₂ = (g₁ * (v₁ / g₁)) * ((d₀ / g₁) * (v₂ / (d₀ / g₁))) := by rw [h1, h2]
        _ = (g₁ * (d₀ / g₁)) * ((v₁ / g₁) * (v₂ / (d₀ / g₁))) := by ring
        _ = d₀ * ((v₁ / g₁) * (v₂ / (d₀ / g₁))) := by rw [h3]
    dsimp only [F, φ]
    rw [hmul, Nat.cast_mul, Nat.cast_mul]; ring
  calc ∑ vp ∈ S, (1 : ℝ) / ((vp.1 * vp.2 : ℕ) : ℝ)
      = ∑ vp ∈ S, F (φ vp) := Finset.sum_congr rfl hval
    _ = ∑ t ∈ S.image φ, F t := (Finset.sum_image hφ_inj).symm
    _ ≤ ∑ t ∈ T, F t := Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hφ_mem)
          fun t _ _ => by dsimp only [F]; positivity
    _ = (d₀.divisors.card : ℝ) / (d₀ : ℝ) * (∑ w ∈ Finset.Icc 1 V, (1 : ℝ) / (w : ℝ)) ^ 2 := by
        dsimp only [T, F]
        rw [Finset.sum_product]
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_product]
        have hinner : ∑ x ∈ Finset.Icc 1 V, ∑ y ∈ Finset.Icc 1 V,
            (1 : ℝ) / (d₀ : ℝ) * (1 / (x : ℝ)) * (1 / (y : ℝ)) =
            (1 / (d₀ : ℝ)) * (∑ w ∈ Finset.Icc 1 V, (1 : ℝ) / (w : ℝ)) ^ 2 := by
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
        rw [hinner]; ring

/- ### 4. Regime 1 (large `D = v₁ * v₂ > Y`) trivial lattice bound -/

private lemma fixed_pair_trivial_card_le {v₁ v₂ : ℕ} (hv1 : 1 ≤ v₁) (hv2 : 1 ≤ v₂)
    {x : ℝ} (hx : 0 ≤ x) :
    let S := (Finset.Icc 1 ⌊x⌋₊).filter fun n =>
      ∃ u₁ u₂ : ℕ, 0 < u₁ ∧ 0 < u₂ ∧ n = u₁ ^ 2 * v₁ ^ 3 + u₂ ^ 2 * v₂ ^ 3
    (S.card : ℝ) ≤ x / ((v₁ * v₂ : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
  intro S
  set B₁ := ⌊Real.sqrt (x / (v₁ : ℝ) ^ 3)⌋₊
  set B₂ := ⌊Real.sqrt (x / (v₂ : ℝ) ^ 3)⌋₊
  have hsub : S ⊆ (Finset.Icc 1 B₁ ×ˢ Finset.Icc 1 B₂).image (fun u => u.1 ^ 2 * v₁ ^ 3 + u.2 ^ 2 * v₂ ^ 3) := by
    intro n hn
    have hm := Finset.mem_filter.mp hn
    obtain ⟨u₁, u₂, hu1, hu2, rfl⟩ := hm.2
    have hn_le : ((u₁ ^ 2 * v₁ ^ 3 + u₂ ^ 2 * v₂ ^ 3 : ℕ) : ℝ) ≤ x :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hm.1).2).trans (Nat.floor_le hx)
    push_cast at hn_le
    have hv1p : (0 : ℝ) < (v₁ : ℝ) ^ 3 := pow_pos (by positivity) 3
    have hv2p : (0 : ℝ) < (v₂ : ℝ) ^ 3 := pow_pos (by positivity) 3
    have hu1_le : u₁ ≤ B₁ := Nat.le_floor (by
      rw [← Real.sqrt_sq (Nat.cast_nonneg u₁)]
      exact Real.sqrt_le_sqrt ((le_div_iff₀ hv1p).mpr (by nlinarith [sq_nonneg (u₂ : ℝ)])))
    have hu2_le : u₂ ≤ B₂ := Nat.le_floor (by
      rw [← Real.sqrt_sq (Nat.cast_nonneg u₂)]
      exact Real.sqrt_le_sqrt ((le_div_iff₀ hv2p).mpr (by nlinarith [sq_nonneg (u₁ : ℝ)])))
    exact Finset.mem_image.mpr ⟨(u₁, u₂), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, hu1_le⟩,
      Finset.mem_Icc.mpr ⟨hu2, hu2_le⟩⟩, rfl⟩
  have hcard : S.card ≤ B₁ * B₂ := by
    calc S.card ≤ ((Finset.Icc 1 B₁ ×ˢ Finset.Icc 1 B₂).image _).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 B₁ ×ˢ Finset.Icc 1 B₂).card := Finset.card_image_le
      _ = B₁ * B₂ := by rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]; simp
  have hv1p : (0 : ℝ) < (v₁ : ℝ) := by positivity
  have hv2p : (0 : ℝ) < (v₂ : ℝ) := by positivity
  have hB1 : (B₁ : ℝ) ≤ Real.sqrt (x / (v₁ : ℝ) ^ 3) := Nat.floor_le (Real.sqrt_nonneg _)
  have hB2 : (B₂ : ℝ) ≤ Real.sqrt (x / (v₂ : ℝ) ^ 3) := Nat.floor_le (Real.sqrt_nonneg _)
  have hprod : Real.sqrt (x / (v₁ : ℝ) ^ 3) * Real.sqrt (x / (v₂ : ℝ) ^ 3) =
      x / ((v₁ * v₂ : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_div hx, Real.sqrt_div hx, div_mul_div_comm, Real.mul_self_sqrt hx]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Nat.cast_mul,
        ← Real.rpow_natCast (v₁ : ℝ) 3, ← Real.rpow_natCast (v₂ : ℝ) 3,
        ← Real.rpow_mul hv1p.le, ← Real.rpow_mul hv2p.le, Real.mul_rpow hv1p.le hv2p.le]
    norm_num
  calc (S.card : ℝ) ≤ ((B₁ * B₂ : ℕ) : ℝ) := Nat.cast_le.mpr hcard
    _ = (B₁ : ℝ) * (B₂ : ℝ) := Nat.cast_mul _ _
    _ ≤ Real.sqrt (x / (v₁ : ℝ) ^ 3) * Real.sqrt (x / (v₂ : ℝ) ^ 3) :=
        mul_le_mul hB1 hB2 (Nat.cast_nonneg B₂) (Real.sqrt_nonneg _)
    _ = x / ((v₁ * v₂ : ℕ) : ℝ) ^ (3 / 2 : ℝ) := hprod

/- ### 5. Fixed small-`D` Case 1 & Case 2 bounds -/

private lemma small_D_case1_le {v₁ v₂ z₀ : ℕ} (hv1 : 1 ≤ v₁) (hv2 : 1 ≤ v₂)
    {x : ℝ} (hx : 4 ≤ x) :
    let D := v₁ * v₂
    let N := ⌊x⌋₊
    let Lplus := (Finset.Icc 3 z₀).filter (fun p => p.Prime ∧ ¬ p ∣ D ∧ jacobiSym (-(D : ℤ)) p = 1)
    let Lminus := (Finset.Icc 3 z₀).filter (fun p => p.Prime ∧ ¬ p ∣ D ∧ jacobiSym (-(D : ℤ)) p = -1)
    let a : ℝ := (2 : ℝ) ^ ((2 : ℝ) / 3)
    let S1 := (Finset.Icc 1 N).filter fun n =>
      (∃ u₁ u₂ : ℕ, 0 < u₁ ∧ 0 < u₂ ∧ n = u₁ ^ 2 * v₁ ^ 3 + u₂ ^ 2 * v₂ ^ 3) ∧
      ((D : ℝ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ ((Lplus.filter (· ∣ n)).card))
    (S1.card : ℝ) ≤ (220 * x / ((D : ℝ) * Real.log x)) *
      Real.exp (2 + a * (∑ p ∈ Lplus, (1 : ℝ) / (p : ℝ)) +
        ∑ p ∈ ((Finset.Icc 1 N).filter Nat.Prime) \ (Lplus ∪ Lminus), (1 : ℝ) / (p : ℝ)) := by
  intro D N Lplus Lminus a S1
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast Nat.mul_pos hv1 hv2
  have ha1 : 1 ≤ a := Real.one_le_rpow (by norm_num) (by norm_num)
  have ha2 : a ≤ 2 := by
    calc a = (2 : ℝ) ^ ((2 : ℝ) / 3) := rfl
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hdisj : Disjoint Lplus Lminus := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have e1 := (Finset.mem_filter.mp h1).2.2.2
    have e2 := (Finset.mem_filter.mp h2).2.2.2
    omega
  -- For every n ∈ S1, D ≤ gFn Lplus Lminus a n
  have hD_le_g : ∀ n ∈ S1, (D : ℝ) ≤ gFn Lplus Lminus a n := by
    intro n hn
    have hm := Finset.mem_filter.mp hn
    have hn_pos : 0 < n := (Finset.mem_Icc.mp hm.1).1
    obtain ⟨u₁, u₂, _, _, hneq⟩ := hm.2.1
    have hω_ge := hm.2.2
    have hg_eq : gFn Lplus Lminus a n = a ^ ((Lplus.filter (· ∣ n)).card) := by
      unfold gFn; rw [if_neg hn_pos.ne']
      have hsub : Lplus.filter (· ∣ n) ⊆ n.primeFactors := fun p hp =>
        Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1,
          (Finset.mem_filter.mp hp).2, hn_pos.ne'⟩
      have hout : ∀ p ∈ n.primeFactors, p ∉ Lplus.filter (· ∣ n) →
          gpFn Lplus Lminus a p (n.factorization p) = 1 := by
        intro p hp hnot
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
        have hnlp : p ∉ Lplus := fun h => hnot (Finset.mem_filter.mpr ⟨h, hpd⟩)
        have hne0 : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp)
        unfold gpFn; rw [if_neg hne0, if_neg hnlp]
        split_ifs with hlm
        · exfalso
          have hlm_mem := Finset.mem_filter.mp hlm.1
          have hp3 : 3 ≤ p := (Finset.mem_Icc.mp hlm_mem.1).1
          have hpv1 : ¬ p ∣ v₁ := fun h => hlm_mem.2.2.1 (dvd_mul_of_dvd_left h v₂)
          have hpv2 : ¬ p ∣ v₂ := fun h => hlm_mem.2.2.1 (dvd_mul_of_dvd_right h v₁)
          have hJ : jacobiSym (-(v₁ * v₂ : ℤ)) p = -1 := by simpa [D] using hlm_mem.2.2.2
          have hev := even_padicValNat_of_jacobiSym_neg_one hpp hp3 hpv1 hpv2 hJ n hn_pos u₁ u₂ hneq
          rw [Nat.factorization_def n hpp] at hlm
          exact (Nat.not_odd_iff_even.mpr hev) hlm.2
        · rfl
      rw [← Finset.prod_subset hsub hout]
      calc ∏ p ∈ Lplus.filter (· ∣ n), gpFn Lplus Lminus a p (n.factorization p)
          = ∏ _p ∈ Lplus.filter (· ∣ n), a := by
            refine Finset.prod_congr rfl fun p hp => ?_
            have hne0 : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hsub hp)
            simp [gpFn, hne0, (Finset.mem_filter.mp hp).1]
        _ = a ^ ((Lplus.filter (· ∣ n)).card) := Finset.prod_const a
    rw [hg_eq]
    have hpow : a ^ ((Lplus.filter (· ∣ n)).card) = ((2 : ℝ) ^ ((Lplus.filter (· ∣ n)).card)) ^ ((2 : ℝ) / 3) := by
      dsimp only [a]
      rw [← Real.rpow_natCast, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by norm_num), mul_comm]
    rw [hpow]
    calc (D : ℝ) = ((D : ℝ) ^ (3 / 2 : ℝ)) ^ ((2 : ℝ) / 3) := by
          rw [← Real.rpow_mul hD_pos.le]; norm_num
      _ ≤ ((2 : ℝ) ^ ((Lplus.filter (· ∣ n)).card)) ^ ((2 : ℝ) / 3) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hD_pos.le _) hω_ge (by norm_num)
  have hmarkov : (S1.card : ℝ) * (D : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, gFn Lplus Lminus a n := by
    calc (S1.card : ℝ) * (D : ℝ) = ∑ _n ∈ S1, (D : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ S1, gFn Lplus Lminus a n := Finset.sum_le_sum hD_le_g
      _ ≤ ∑ n ∈ Finset.Icc 1 N, gFn Lplus Lminus a n :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ => gFn_nonneg (by linarith) n
  have hmult := mult_sum_upper hdisj ha1 ha2 hx
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hsub_lp : ((Finset.Icc 1 N).filter Nat.Prime) ∩ Lplus ⊆ Lplus := Finset.inter_subset_right
  have hlp_le : ∑ p ∈ ((Finset.Icc 1 N).filter Nat.Prime) ∩ Lplus, (1 : ℝ) / (p : ℝ) ≤
      ∑ p ∈ Lplus, (1 : ℝ) / (p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_lp fun p _ _ => by positivity
  have hexp_le : Real.exp (2 + a * (∑ p ∈ ((Finset.Icc 1 N).filter Nat.Prime) ∩ Lplus, (1 : ℝ) / (p : ℝ)) +
        ∑ p ∈ ((Finset.Icc 1 N).filter Nat.Prime) \ (Lplus ∪ Lminus), (1 : ℝ) / (p : ℝ)) ≤
      Real.exp (2 + a * (∑ p ∈ Lplus, (1 : ℝ) / (p : ℝ)) +
        ∑ p ∈ ((Finset.Icc 1 N).filter Nat.Prime) \ (Lplus ∪ Lminus), (1 : ℝ) / (p : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hcomb := (hmarkov.trans hmult).trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
  have hrhs_eq : (220 * x / ((D : ℝ) * Real.log x)) *
      Real.exp (2 + a * (∑ p ∈ Lplus, (1 : ℝ) / (p : ℝ)) +
        ∑ p ∈ ((Finset.Icc 1 N).filter Nat.Prime) \ (Lplus ∪ Lminus), (1 : ℝ) / (p : ℝ)) =
      ((220 * x / Real.log x) *
        Real.exp (2 + a * (∑ p ∈ Lplus, (1 : ℝ) / (p : ℝ)) +
          ∑ p ∈ ((Finset.Icc 1 N).filter Nat.Prime) \ (Lplus ∪ Lminus), (1 : ℝ) / (p : ℝ))) / (D : ℝ) := by ring
  rw [hrhs_eq]
  exact (le_div_iff₀ hD_pos).mpr hcomb

private lemma small_D_case2_le (I : PartDInputs) {v₁ v₂ z₀ K Msel : ℕ}
    (hv1 : 1 ≤ v₁) (hv2 : 1 ≤ v₂) (hz0 : 1 ≤ z₀) {x : ℝ} (hx : 4 ≤ x)
    (hK : ∀ k : ℕ, (2 : ℝ) ^ k < ((v₁ * v₂ : ℕ) : ℝ) ^ (3 / 2 : ℝ) → k ≤ K)
    (hchern : ∑ p ∈ (Finset.Icc 3 z₀).filter (fun p => p.Prime ∧ ¬ p ∣ v₁ * v₂ ∧ jacobiSym (-(v₁ * v₂ : ℤ)) p = 1),
      (2 * (p : ℝ) - 1) / (((p : ℝ) - 1) ^ 2) ≤ ((Msel : ℝ) - 2) * Real.log 2) :
    let D := v₁ * v₂
    let N := ⌊x⌋₊
    let Lplus := (Finset.Icc 3 z₀).filter (fun p => p.Prime ∧ ¬ p ∣ D ∧ jacobiSym (-(D : ℤ)) p = 1)
    let alpha : ℝ := 1 - (2 : ℝ) ^ (-(1 : ℝ) / 3)
    let S2 := (Finset.Icc 1 N).filter fun n =>
      (∃ u₁ u₂ : ℕ, 0 < u₁ ∧ 0 < u₂ ∧ n = u₁ ^ 2 * v₁ ^ 3 + u₂ ^ 2 * v₂ ^ 3) ∧
      ((2 : ℝ) ^ ((Lplus.filter (· ∣ n)).card) < (D : ℝ) ^ (3 / 2 : ℝ))
    (S2.card : ℝ) ≤
      (2 * Real.pi * Real.exp 1) * (x / (D : ℝ)) * Real.exp (-2 * alpha * ∑ p ∈ Lplus, (1 : ℝ) / (p : ℝ)) +
      50 * (D : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ K * ((z₀ : ℝ) ^ K) * ((z₀ : ℝ) ^ (4 * Msel)) * (Real.sqrt x + 1) := by
  intro D N Lplus alpha S2
  set c : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 3)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hc_le1 : c ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast Nat.mul_pos hv1 hv2
  set B := ⌊Real.sqrt x⌋₊
  set Dsel := z₀ ^ Msel
  have hDsel : 1 ≤ Dsel := one_le_pow₀ hz0
  -- Group S2 by A = Lplus.filter (· ∣ n)
  let subs := Lplus.powerset.filter (fun A => A.card ≤ K)
  -- For each n ∈ S2, 1 ≤ D^(1/2) * c^(A.card)
  have hweight : ∀ n ∈ S2, (1 : ℝ) ≤ (D : ℝ) ^ (1 / 2 : ℝ) * c ^ ((Lplus.filter (· ∣ n)).card) := by
    intro n hn
    have hlt := (Finset.mem_filter.mp hn).2.2
    have hpow : c ^ ((Lplus.filter (· ∣ n)).card) = ((2 : ℝ) ^ ((Lplus.filter (· ∣ n)).card)) ^ (-(1 : ℝ) / 3) := by
      dsimp only [c]
      rw [← Real.rpow_natCast, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by norm_num), mul_comm]
    rw [hpow]
    have hinv : ((D : ℝ) ^ (3 / 2 : ℝ)) ^ (-(1 : ℝ) / 3) ≤ ((2 : ℝ) ^ ((Lplus.filter (· ∣ n)).card)) ^ (-(1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlt.le (by norm_num)
    have hmul_id : (D : ℝ) ^ (1 / 2 : ℝ) * ((D : ℝ) ^ (3 / 2 : ℝ)) ^ (-(1 : ℝ) / 3) = 1 := by
      rw [← Real.rpow_mul hD_pos.le, ← Real.rpow_add hD_pos]; norm_num
    nlinarith [Real.rpow_pos_of_pos hD_pos (1 / 2 : ℝ)]
  -- Each n ∈ S2 with Lplus.filter (· ∣ n) = A maps into the sifted set S(A)
  let siftedOf : Finset ℕ → Finset (ℕ × ℕ) := fun A =>
    let m₀ := ∏ q ∈ A, q
    let L' := Lplus \ A
    (Finset.Icc 1 B ×ˢ Finset.Icc 1 B).filter fun ab =>
      m₀ ∣ ab.1 ^ 2 * v₁ ^ 3 + ab.2 ^ 2 * v₂ ^ 3 ∧
      (ab.1 : ℝ) ^ 2 * (v₁ : ℝ) ^ 3 + (ab.2 : ℝ) ^ 2 * (v₂ : ℝ) ^ 3 ≤ x ∧
      ∀ ℓ ∈ L', ¬ ℓ ∣ ab.1 ^ 2 * v₁ ^ 3 + ab.2 ^ 2 * v₂ ^ 3
  have hfiber_le : ∀ A ∈ subs,
      ((S2.filter (fun n => Lplus.filter (· ∣ n) = A)).card : ℝ) ≤ ((siftedOf A).card : ℝ) := by
    intro A hA
    have hA_sub : A ⊆ Lplus := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
    have hnat : (S2.filter (fun n => Lplus.filter (· ∣ n) = A)).card ≤ (siftedOf A).card := by
      have hsub : S2.filter (fun n => Lplus.filter (· ∣ n) = A) ⊆
          (siftedOf A).image (fun ab => ab.1 ^ 2 * v₁ ^ 3 + ab.2 ^ 2 * v₂ ^ 3) := by
        intro n hn
        have hm := Finset.mem_filter.mp hn
        have hnS2 := Finset.mem_filter.mp hm.1
        obtain ⟨u₁, u₂, hu1, hu2, hneq⟩ := hnS2.2.1
        have hAeq : Lplus.filter (· ∣ n) = A := hm.2
        have hn_le : (n : ℝ) ≤ x := (Nat.cast_le.mpr (Finset.mem_Icc.mp hnS2.1).2).trans (Nat.floor_le (by linarith))
        have hn_eqR : (u₁ : ℝ) ^ 2 * (v₁ : ℝ) ^ 3 + (u₂ : ℝ) ^ 2 * (v₂ : ℝ) ^ 3 ≤ x := by
          have : ((u₁ ^ 2 * v₁ ^ 3 + u₂ ^ 2 * v₂ ^ 3 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hneq.symm
          push_cast at this; linarith
        have hu1_le : u₁ ≤ B := Nat.le_floor (by
          rw [← Real.sqrt_sq (Nat.cast_nonneg u₁)]
          have hv1_3 : (1 : ℝ) ≤ (v₁ : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hv1)
          exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (u₁ : ℝ), sq_nonneg (u₂ : ℝ), pow_nonneg (Nat.cast_nonneg (α := ℝ) v₂) 3]))
        have hu2_le : u₂ ≤ B := Nat.le_floor (by
          rw [← Real.sqrt_sq (Nat.cast_nonneg u₂)]
          have hv2_3 : (1 : ℝ) ≤ (v₂ : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hv2)
          exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (u₁ : ℝ), sq_nonneg (u₂ : ℝ), pow_nonneg (Nat.cast_nonneg (α := ℝ) v₁) 3]))
        have hm0_dvd : (∏ q ∈ A, q) ∣ u₁ ^ 2 * v₁ ^ 3 + u₂ ^ 2 * v₂ ^ 3 := by
          rw [← hneq]
          have hall : ∀ q ∈ A, q ∣ n := fun q hq => by
            rw [← hAeq] at hq; exact (Finset.mem_filter.mp hq).2
          have hpr : ∀ q ∈ A, q.Prime := fun q hq => (Finset.mem_filter.mp (hA_sub hq)).2.1
          have hprod_dvd : ∀ (U : Finset ℕ), (∀ q ∈ U, q ∣ n) → (∀ q ∈ U, q.Prime) → (∏ q ∈ U, q) ∣ n := by
            intro U
            induction U using Finset.induction_on with
            | empty => intro _ _; simp
            | @insert q T hqT ih =>
              intro hall' hpr'
              rw [Finset.prod_insert hqT]
              have hcop : q.Coprime (∏ ℓ ∈ T, ℓ) := Nat.Coprime.prod_right fun ℓ hℓ =>
                (Nat.coprime_primes (hpr' q (Finset.mem_insert_self q T)) (hpr' ℓ (Finset.mem_insert_of_mem hℓ))).mpr
                  fun heq => hqT (heq ▸ hℓ)
              exact hcop.mul_dvd_of_dvd_of_dvd (hall' q (Finset.mem_insert_self q T))
                (ih (fun ℓ hℓ => hall' ℓ (Finset.mem_insert_of_mem hℓ)) (fun ℓ hℓ => hpr' ℓ (Finset.mem_insert_of_mem hℓ)))
          exact hprod_dvd A hall hpr
        have hsift : ∀ ℓ ∈ Lplus \ A, ¬ ℓ ∣ u₁ ^ 2 * v₁ ^ 3 + u₂ ^ 2 * v₂ ^ 3 := by
          intro ℓ hℓ hdvd
          have hmem := Finset.mem_sdiff.mp hℓ
          have h1 : ℓ ∈ Lplus.filter (· ∣ n) := Finset.mem_filter.mpr ⟨hmem.1, hneq ▸ hdvd⟩
          rw [hAeq] at h1; exact hmem.2 h1
        exact Finset.mem_image.mpr ⟨(u₁, u₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hu1, hu1_le⟩, Finset.mem_Icc.mpr ⟨hu2, hu2_le⟩⟩, hm0_dvd, hn_eqR, hsift⟩, hneq.symm⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    exact_mod_cast hnat
  -- Sum weighted fibers over subs
  have hS2_le_sum : (S2.card : ℝ) ≤
      ∑ A ∈ subs, ((D : ℝ) ^ (1 / 2 : ℝ) * c ^ A.card) * ((siftedOf A).card : ℝ) := by
    have h1 : (S2.card : ℝ) ≤ ∑ n ∈ S2, (D : ℝ) ^ (1 / 2 : ℝ) * c ^ ((Lplus.filter (· ∣ n)).card) := by
      calc (S2.card : ℝ) = ∑ _n ∈ S2, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑ n ∈ S2, (D : ℝ) ^ (1 / 2 : ℝ) * c ^ ((Lplus.filter (· ∣ n)).card) := Finset.sum_le_sum hweight
    have h2 : ∑ n ∈ S2, (D : ℝ) ^ (1 / 2 : ℝ) * c ^ ((Lplus.filter (· ∣ n)).card) =
        ∑ A ∈ subs, ∑ _n ∈ S2.filter (fun n => Lplus.filter (· ∣ n) = A), ((D : ℝ) ^ (1 / 2 : ℝ) * c ^ A.card) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun n => Lplus.filter (· ∣ n)) (t := subs)]
      · refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun n hn => by
          rw [(Finset.mem_filter.mp hn).2]
      · intro n hn
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
          hK _ (Finset.mem_filter.mp hn).2.2⟩
    rw [h2] at h1
    refine h1.trans (Finset.sum_le_sum fun A hA => ?_)
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hfiber_le A hA) (by positivity)
  -- Apply Selberg sieve for each A ∈ subs
  let hSel : ℕ → ℝ := fun ℓ => (2 * (ℓ : ℝ) - 1) / (((ℓ : ℝ) - 1) ^ 2)
  have hhSel_pos : ∀ ℓ ∈ Lplus, 0 < hSel ℓ := fun ℓ hℓ => by
    have h3 : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1
    dsimp only [hSel]; exact div_pos (by linarith) (sq_pos_of_pos (by linarith))
  have hsel_each : ∀ A ∈ subs,
      ((siftedOf A).card : ℝ) ≤
        (2 : ℝ) ^ A.card *
          ((Real.pi * x / ((∏ q ∈ A, (q : ℝ)) * (D : ℝ) ^ (3 / 2 : ℝ))) /
            ((1 / 2 : ℝ) * ∏ ℓ ∈ Lplus \ A, (1 + hSel ℓ)) +
            50 * ((z₀ : ℝ) ^ (4 * Msel)) * (Real.sqrt x + 1)) := by
    intro A hA
    have hA_sub : A ⊆ Lplus := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
    set m₀ := ∏ q ∈ A, q
    have hA_pr : ∀ q ∈ A, q.Prime := fun q hq => (Finset.mem_filter.mp (hA_sub hq)).2.1
    have hm0_pos : 1 ≤ m₀ := Finset.prod_pos fun q hq => (hA_pr q hq).pos
    have hm0_sf : Squarefree m₀ := I.squarefree_prod_primes A hA_pr
    have hm0_pf : m₀.primeFactors = A := I.primeFactors_prod_primes A hA_pr
    have hm0_c1 : ∀ q ∈ m₀.primeFactors, ¬ q ∣ v₁ := fun q hq => by
      rw [hm0_pf] at hq
      exact fun h => (Finset.mem_filter.mp (hA_sub hq)).2.2.1 (dvd_mul_of_dvd_left h v₂)
    have hm0_J : ∀ q ∈ m₀.primeFactors, jacobiSym (-(v₁ * v₂ : ℤ)) q = 1 := fun q hq => by
      rw [hm0_pf] at hq; simpa [D] using (Finset.mem_filter.mp (hA_sub hq)).2.2.2
    have hL' : ∀ ℓ ∈ Lplus \ A, ℓ.Prime ∧ 3 ≤ ℓ ∧ ¬ ℓ ∣ v₁ ∧ ¬ ℓ ∣ v₂ ∧ ¬ ℓ ∣ m₀ ∧
        jacobiSym (-(v₁ * v₂ : ℤ)) ℓ = 1 ∧ ℓ ≤ z₀ := by
      intro ℓ hℓ
      have hm := Finset.mem_sdiff.mp hℓ
      have hf := Finset.mem_filter.mp hm.1
      have hi := Finset.mem_Icc.mp hf.1
      have hndvd : ¬ ℓ ∣ m₀ := fun hd => by
        have : ℓ ∈ m₀.primeFactors := Nat.mem_primeFactors.mpr ⟨hf.2.1, hd, by omega⟩
        rw [hm0_pf] at this; exact hm.2 this
      exact ⟨hf.2.1, hi.1, fun h => hf.2.2.1 (dvd_mul_of_dvd_left h v₂),
        fun h => hf.2.2.1 (dvd_mul_of_dvd_right h v₁), hndvd, by simpa [D] using hf.2.2.2, hi.2⟩
    -- Chernoff denominator ≥ (1/2) * ∏_{ℓ ∈ Lplus \ A} (1 + hSel ℓ)
    have hP1_pos : 0 < ∏ ℓ ∈ Lplus \ A, (1 + hSel ℓ) :=
      Finset.prod_pos fun ℓ hℓ => by linarith [hhSel_pos ℓ (Finset.mem_sdiff.mp hℓ).1]
    have hchern_A : (1 / 2 : ℝ) * (∏ ℓ ∈ Lplus \ A, (1 + hSel ℓ)) ≤
        (∏ ℓ ∈ Lplus \ A, (1 + hSel ℓ)) - ((1 : ℝ) / 2) ^ Msel * (∏ ℓ ∈ Lplus \ A, (1 + 2 * hSel ℓ)) := by
      have hrat : (∏ ℓ ∈ Lplus \ A, (1 + 2 * hSel ℓ)) / (∏ ℓ ∈ Lplus \ A, (1 + hSel ℓ)) ≤
          Real.exp (∑ ℓ ∈ Lplus, hSel ℓ) := by
        rw [← Finset.prod_div_distrib]
        calc ∏ ℓ ∈ Lplus \ A, ((1 + 2 * hSel ℓ) / (1 + hSel ℓ))
            ≤ ∏ ℓ ∈ Lplus \ A, Real.exp (hSel ℓ) := by
              refine Finset.prod_le_prod (fun ℓ hℓ => by
                have hp := hhSel_pos ℓ (Finset.mem_sdiff.mp hℓ).1; positivity) fun ℓ hℓ => ?_
              have hp := hhSel_pos ℓ (Finset.mem_sdiff.mp hℓ).1
              have h1 : (1 + 2 * hSel ℓ) / (1 + hSel ℓ) ≤ hSel ℓ + 1 := by
                rw [div_le_iff₀ (by linarith)]; nlinarith
              exact h1.trans (Real.add_one_le_exp _)
          _ = Real.exp (∑ ℓ ∈ Lplus \ A, hSel ℓ) := (Real.exp_sum _ _).symm
          _ ≤ Real.exp (∑ ℓ ∈ Lplus, hSel ℓ) := Real.exp_le_exp.mpr
                (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun ℓ hℓ _ => (hhSel_pos ℓ hℓ).le)
      have hpow_le : ((1 : ℝ) / 2) ^ Msel * Real.exp (∑ ℓ ∈ Lplus, hSel ℓ) ≤ 1 / 2 := by
        have h1 : ((1 : ℝ) / 2) ^ Msel = Real.exp (-(Msel : ℝ) * Real.log 2) := by
          rw [show (1 : ℝ) / 2 = (2 : ℝ)⁻¹ by norm_num, inv_pow, ← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ Msel),
              Real.log_pow, ← Real.exp_neg]; congr 1; ring
        have h2 : (1 : ℝ) / 2 = Real.exp (-Real.log 2) := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
        rw [h1, ← Real.exp_add, h2]
        apply Real.exp_le_exp.mpr
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hsum_le : ∑ ℓ ∈ Lplus, hSel ℓ ≤ ((Msel : ℝ) - 2) * Real.log 2 := hchern
        linarith
      have hmul := (div_le_iff₀ hP1_pos).mp hrat
      have hmul2 := mul_le_mul_of_nonneg_left hmul (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) Msel)
      nlinarith
    have hSD_pos : 0 < (∏ ℓ ∈ Lplus \ A, (1 + hSel ℓ)) -
        ((1 : ℝ) / 2) ^ Msel * (∏ ℓ ∈ Lplus \ A, (1 + 2 * hSel ℓ)) := by linarith
    have hsel := I.selberg_quad_upper_chernoff_gen hv1 hv2 hm0_pos hm0_sf hm0_c1 hm0_J hL' hz0 hDsel
      (M := Msel) (D := Dsel) le_rfl (by linarith : (0 : ℝ) ≤ x) hSD_pos
    dsimp only [siftedOf]
    refine hsel.trans ?_
    rw [hm0_pf]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    apply add_le_add
    · have hm0_cast : (m₀ : ℝ) = ∏ q ∈ A, (q : ℝ) := by dsimp only [m₀]; rw [Nat.cast_prod]
      rw [hm0_cast]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hchern_A
    · have hDsel4 : ((Dsel : ℝ) ^ 4) = (z₀ : ℝ) ^ (4 * Msel) := by
        dsimp only [Dsel]; push_cast; rw [← pow_mul, mul_comm]
      have hsq_le : Real.sqrt (x / (m₀ : ℝ)) ≤ Real.sqrt x :=
        Real.sqrt_le_sqrt (div_le_self (by linarith) (by exact_mod_cast hm0_pos))
      rw [hDsel4]
      exact mul_le_mul_of_nonneg_left (by linarith only [hsq_le]) (by positivity)
  -- Split main term + error term
  have hmain_sum : ∑ A ∈ subs, ((D : ℝ) ^ (1 / 2 : ℝ) * c ^ A.card) *
      ((2 : ℝ) ^ A.card * ((Real.pi * x / ((∏ q ∈ A, (q : ℝ)) * (D : ℝ) ^ (3 / 2 : ℝ))) /
        ((1 / 2 : ℝ) * ∏ ℓ ∈ Lplus \ A, (1 + hSel ℓ)))) ≤
      (2 * Real.pi * Real.exp 1) * (x / (D : ℝ)) * Real.exp (-2 * alpha * ∑ p ∈ Lplus, (1 : ℝ) / (p : ℝ)) := by
    have hPfull_pos : 0 < ∏ ℓ ∈ Lplus, (1 + hSel ℓ) :=
      Finset.prod_pos fun ℓ hℓ => by linarith [hhSel_pos ℓ hℓ]
    have hrew : ∀ A ∈ subs,
        ((D : ℝ) ^ (1 / 2 : ℝ) * c ^ A.card) *
          ((2 : ℝ) ^ A.card * ((Real.pi * x / ((∏ q ∈ A, (q : ℝ)) * (D : ℝ) ^ (3 / 2 : ℝ))) /
            ((1 / 2 : ℝ) * ∏ ℓ ∈ Lplus \ A, (1 + hSel ℓ)))) =
        (2 * Real.pi * (x / (D : ℝ)) / (∏ ℓ ∈ Lplus, (1 + hSel ℓ))) *
          ∏ q ∈ A, ((2 * c / (q : ℝ)) * (1 + hSel q)) := by
      intro A hA
      have hA_sub : A ⊆ Lplus := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
      have hsplitP : (∏ ℓ ∈ Lplus \ A, (1 + hSel ℓ)) * (∏ q ∈ A, (1 + hSel q)) = ∏ ℓ ∈ Lplus, (1 + hSel ℓ) :=
        Finset.prod_sdiff hA_sub
      have hprod_A : ∏ q ∈ A, ((2 * c / (q : ℝ)) * (1 + hSel q)) =
          (2 : ℝ) ^ A.card * c ^ A.card * (∏ q ∈ A, (1 + hSel q)) / (∏ q ∈ A, (q : ℝ)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const, mul_pow]; ring
      have hPA_ne : ∏ q ∈ A, (1 + hSel q) ≠ 0 :=
        (Finset.prod_pos fun q hq => by linarith [hhSel_pos q (hA_sub hq)]).ne'
      have hPm_ne : ∏ q ∈ A, (q : ℝ) ≠ 0 :=
        (Finset.prod_pos fun q hq => by exact_mod_cast (Finset.mem_filter.mp (hA_sub hq)).2.1.pos).ne'
      have hPs_ne : ∏ ℓ ∈ Lplus \ A, (1 + hSel ℓ) ≠ 0 :=
        (Finset.prod_pos fun ℓ hℓ => by linarith [hhSel_pos ℓ (Finset.mem_sdiff.mp hℓ).1]).ne'
      rw [hprod_A, ← hsplitP]
      have hD32_ne : (D : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hD_pos _).ne'
      have hD_eq : (D : ℝ) ^ (3 / 2 : ℝ) = (D : ℝ) * (D : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_one_add' hD_pos.le (by norm_num)]; congr 1; norm_num
      rw [hD_eq]
      field_simp [hD_pos.ne', (Real.rpow_pos_of_pos hD_pos (1 / 2 : ℝ)).ne', hPA_ne, hPm_ne, hPs_ne]
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
    have hsum_all : ∑ A ∈ subs, ∏ q ∈ A, ((2 * c / (q : ℝ)) * (1 + hSel q)) ≤
        ∏ q ∈ Lplus, (1 + (2 * c / (q : ℝ)) * (1 + hSel q)) := by
      calc ∑ A ∈ subs, ∏ q ∈ A, ((2 * c / (q : ℝ)) * (1 + hSel q))
          ≤ ∑ A ∈ Lplus.powerset, ∏ q ∈ A, ((2 * c / (q : ℝ)) * (1 + hSel q)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun A hA _ =>
              Finset.prod_nonneg fun q hq => mul_nonneg (by positivity)
                (by linarith [hhSel_pos q (Finset.mem_powerset.mp hA hq)])
        _ = ∏ q ∈ Lplus, (1 + (2 * c / (q : ℝ)) * (1 + hSel q)) := (Finset.prod_one_add _).symm
    have hratio : (∏ q ∈ Lplus, (1 + (2 * c / (q : ℝ)) * (1 + hSel q))) / (∏ q ∈ Lplus, (1 + hSel q)) ≤
        Real.exp 1 * Real.exp (-2 * alpha * ∑ q ∈ Lplus, (1 : ℝ) / (q : ℝ)) := by
      rw [← Finset.prod_div_distrib, ← Real.exp_add]
      have hfactor : ∀ q ∈ Lplus,
          (1 + (2 * c / (q : ℝ)) * (1 + hSel q)) / (1 + hSel q) ≤
            Real.exp (-2 * alpha / (q : ℝ) + 1 / ((q : ℝ) ^ 2)) := by
        intro q hq
        have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
        have h1h : 1 + hSel q = (q : ℝ) ^ 2 / (((q : ℝ) - 1) ^ 2) := by
          dsimp only [hSel]; field_simp [(by linarith : (q : ℝ) - 1 ≠ 0)]; ring
        have halg : (1 + (2 * c / (q : ℝ)) * (1 + hSel q)) / (1 + hSel q) =
            1 + (-2 * alpha / (q : ℝ) + 1 / ((q : ℝ) ^ 2)) := by
          have halpha_eq : alpha = 1 - c := rfl
          rw [h1h, halpha_eq]
          field_simp [(by linarith : (q : ℝ) ≠ 0), (by linarith : (q : ℝ) - 1 ≠ 0)]; ring
        rw [halg, add_comm]
        exact Real.add_one_le_exp _
      have hinv2 : ∑ q ∈ Lplus, (1 : ℝ) / ((q : ℝ) ^ 2) ≤ 1 := by
        have hsub : Lplus ⊆ Finset.Icc 2 z₀ := fun q hq =>
          Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1; omega,
            (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => by positivity).trans
          (I.inv_sq_sum_le_one z₀)
      calc ∏ q ∈ Lplus, ((1 + (2 * c / (q : ℝ)) * (1 + hSel q)) / (1 + hSel q))
          ≤ ∏ q ∈ Lplus, Real.exp (-2 * alpha / (q : ℝ) + 1 / ((q : ℝ) ^ 2)) :=
            Finset.prod_le_prod (fun q hq => by
              have := hhSel_pos q hq; positivity) hfactor
        _ = Real.exp (∑ q ∈ Lplus, (-2 * alpha / (q : ℝ) + 1 / ((q : ℝ) ^ 2))) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp (1 + -2 * alpha * ∑ q ∈ Lplus, (1 : ℝ) / (q : ℝ)) := by
            apply Real.exp_le_exp.mpr
            rw [Finset.sum_add_distrib, Finset.mul_sum]
            have heq : ∑ q ∈ Lplus, -2 * alpha / (q : ℝ) = ∑ q ∈ Lplus, (-2 * alpha) * ((1 : ℝ) / (q : ℝ)) :=
              Finset.sum_congr rfl fun q _ => by ring
            linarith
    calc (2 * Real.pi * (x / (D : ℝ)) / (∏ ℓ ∈ Lplus, (1 + hSel ℓ))) *
            ∑ A ∈ subs, ∏ q ∈ A, ((2 * c / (q : ℝ)) * (1 + hSel q))
        ≤ (2 * Real.pi * (x / (D : ℝ))) *
            ((∏ q ∈ Lplus, (1 + (2 * c / (q : ℝ)) * (1 + hSel q))) / (∏ ℓ ∈ Lplus, (1 + hSel ℓ))) := by
          rw [div_mul_eq_mul_div, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum_all hPfull_pos.le) (by positivity)
      _ ≤ (2 * Real.pi * (x / (D : ℝ))) *
            (Real.exp 1 * Real.exp (-2 * alpha * ∑ q ∈ Lplus, (1 : ℝ) / (q : ℝ))) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (2 * Real.pi * Real.exp 1) * (x / (D : ℝ)) * Real.exp (-2 * alpha * ∑ p ∈ Lplus, (1 : ℝ) / (p : ℝ)) := by ring
  -- Error term sum over A ∈ subs: subs.card ≤ z₀ ^ K via A ↦ ∏ q ∈ A, q
  have herr_sum : ∑ A ∈ subs, ((D : ℝ) ^ (1 / 2 : ℝ) * c ^ A.card) *
      ((2 : ℝ) ^ A.card * (50 * ((z₀ : ℝ) ^ (4 * Msel)) * (Real.sqrt x + 1))) ≤
      50 * (D : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ K * ((z₀ : ℝ) ^ K) * ((z₀ : ℝ) ^ (4 * Msel)) * (Real.sqrt x + 1) := by
    have hsubs_card : (subs.card : ℝ) ≤ (z₀ : ℝ) ^ K := by
      have hinj : subs.card ≤ (Finset.Icc 1 (z₀ ^ K)).card := by
        refine Finset.card_le_card_of_injOn (fun A => ∏ q ∈ A, q) ?_ ?_
        · intro A hA
          have hA_sub : A ⊆ Lplus := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
          have hA_card : A.card ≤ K := (Finset.mem_filter.mp hA).2
          have hpos : 1 ≤ ∏ q ∈ A, q := Finset.prod_pos fun q hq => (Finset.mem_filter.mp (hA_sub hq)).2.1.pos
          have hle : ∏ q ∈ A, q ≤ z₀ ^ K := calc
            ∏ q ∈ A, q ≤ ∏ _q ∈ A, z₀ := Finset.prod_le_prod' fun q hq => (Finset.mem_Icc.mp (Finset.mem_filter.mp (hA_sub hq)).1).2
            _ = z₀ ^ A.card := Finset.prod_const z₀
            _ ≤ z₀ ^ K := Nat.pow_le_pow_right hz0 hA_card
          exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hpos, hle⟩)
        · intro A₁ h1 A₂ h2 hEq
          dsimp only at hEq
          have hp1 : ∀ q ∈ A₁, q.Prime := fun q hq => (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1 hq)).2.1
          have hp2 : ∀ q ∈ A₂, q.Prime := fun q hq => (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1 hq)).2.1
          rw [← I.primeFactors_prod_primes A₁ hp1, ← I.primeFactors_prod_primes A₂ hp2, hEq]
      rw [Nat.card_Icc] at hinj
      exact_mod_cast (by omega : subs.card ≤ z₀ ^ K)
    calc ∑ A ∈ subs, ((D : ℝ) ^ (1 / 2 : ℝ) * c ^ A.card) *
            ((2 : ℝ) ^ A.card * (50 * ((z₀ : ℝ) ^ (4 * Msel)) * (Real.sqrt x + 1)))
        ≤ ∑ _A ∈ subs, ((D : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ K * (50 * ((z₀ : ℝ) ^ (4 * Msel)) * (Real.sqrt x + 1))) := by
          refine Finset.sum_le_sum fun A hA => ?_
          have hA_le : A.card ≤ K := (Finset.mem_filter.mp hA).2
          have hc_pow : c ^ A.card ≤ 1 := pow_le_one₀ hc_pos.le hc_le1
          have h2_pow : (2 : ℝ) ^ A.card ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hA_le
          have h1 : c ^ A.card * (2 : ℝ) ^ A.card ≤ (2 : ℝ) ^ K :=
            (mul_le_of_le_one_left (pow_nonneg (by norm_num) A.card) hc_pow).trans h2_pow
          have hfac_nn : 0 ≤ (D : ℝ) ^ (1 / 2 : ℝ) * (50 * ((z₀ : ℝ) ^ (4 * Msel)) * (Real.sqrt x + 1)) := by positivity
          have hmul := mul_le_mul_of_nonneg_left h1 hfac_nn
          linarith only [hmul]
      _ = (subs.card : ℝ) * ((D : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ K * (50 * ((z₀ : ℝ) ^ (4 * Msel)) * (Real.sqrt x + 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((z₀ : ℝ) ^ K) * ((D : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ K * (50 * ((z₀ : ℝ) ^ (4 * Msel)) * (Real.sqrt x + 1))) :=
          mul_le_mul_of_nonneg_right hsubs_card (by positivity)
      _ = 50 * (D : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ K * ((z₀ : ℝ) ^ K) * ((z₀ : ℝ) ^ (4 * Msel)) * (Real.sqrt x + 1) := by ring
  calc (S2.card : ℝ)
      ≤ ∑ A ∈ subs, ((D : ℝ) ^ (1 / 2 : ℝ) * c ^ A.card) * ((siftedOf A).card : ℝ) := hS2_le_sum
    _ ≤ ∑ A ∈ subs, ((D : ℝ) ^ (1 / 2 : ℝ) * c ^ A.card) *
          ((2 : ℝ) ^ A.card * ((Real.pi * x / ((∏ q ∈ A, (q : ℝ)) * (D : ℝ) ^ (3 / 2 : ℝ))) /
            ((1 / 2 : ℝ) * ∏ ℓ ∈ Lplus \ A, (1 + hSel ℓ)) +
            50 * ((z₀ : ℝ) ^ (4 * Msel)) * (Real.sqrt x + 1))) :=
        Finset.sum_le_sum fun A hA => mul_le_mul_of_nonneg_left (hsel_each A hA) (by positivity)
    _ = (∑ A ∈ subs, ((D : ℝ) ^ (1 / 2 : ℝ) * c ^ A.card) *
          ((2 : ℝ) ^ A.card * ((Real.pi * x / ((∏ q ∈ A, (q : ℝ)) * (D : ℝ) ^ (3 / 2 : ℝ))) /
            ((1 / 2 : ℝ) * ∏ ℓ ∈ Lplus \ A, (1 + hSel ℓ))))) +
        (∑ A ∈ subs, ((D : ℝ) ^ (1 / 2 : ℝ) * c ^ A.card) *
          ((2 : ℝ) ^ A.card * (50 * ((z₀ : ℝ) ^ (4 * Msel)) * (Real.sqrt x + 1)))) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun A _ => by ring
    _ ≤ _ := add_le_add hmain_sum herr_sum

/- ### 6. Final Blomer-Granville Upper Bound Assembly (`H2`) -/

private lemma alpha_bounds :
    (1 / 5 : ℝ) < 1 - (2 : ℝ) ^ (-(1 : ℝ) / 3) ∧
    1 - (2 : ℝ) ^ (-(1 : ℝ) / 3) < (21 / 100 : ℝ) ∧
    (3 / 2 : ℝ) * (1 - (2 : ℝ) ^ (-(1 : ℝ) / 3)) < (1 / 3 : ℝ) := by
  have hc_pos : 0 < (2 : ℝ) ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
  have hc_cube : ((2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ 3 = 1 / 2 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 : ℝ) / 3)) 3, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hc_gt : (79 / 100 : ℝ) < (2 : ℝ) ^ (-(1 : ℝ) / 3) := by
    by_contra hle; push Not at hle
    have h3 : ((2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ 3 ≤ (79 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ hc_pos.le hle 3
    rw [hc_cube] at h3; norm_num at h3
  have hc_lt : (2 : ℝ) ^ (-(1 : ℝ) / 3) < (4 / 5 : ℝ) := by
    by_contra hge; push Not at hge
    have h3 : (4 / 5 : ℝ) ^ 3 ≤ ((2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
    rw [hc_cube] at h3; norm_num at h3
  refine ⟨by linarith, by linarith, by linarith⟩

private lemma exp_dom_pow4 {t : ℝ} (ht : 0 ≤ t) : t ^ 4 / 24 ≤ Real.exp t := by
  have h4 := Real.sum_le_exp_of_nonneg ht 5
  simp [Finset.sum_range_succ, Nat.factorial] at h4
  nlinarith only [h4, ht, pow_nonneg ht 2, pow_nonneg ht 3]

private lemma sum_prod_inv_eq_sq (V : ℕ) :
    ∑ vp ∈ Finset.Icc 1 V ×ˢ Finset.Icc 1 V, (1 : ℝ) / (vp.1 : ℝ) * (1 / (vp.2 : ℝ)) =
      (∑ v ∈ Finset.Icc 1 V, (1 : ℝ) / (v : ℝ)) ^ 2 := by
  rw [Finset.sum_product, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v₁ _ => ?_
  rw [Finset.mul_sum]

private lemma main_H2_params (I : PartDInputs) {x : ℝ}
    (hx : Real.exp (Real.exp (Real.exp (100 : ℝ))) ≤ x) :
    let u := Real.log (Real.log x)
    let N := ⌊x⌋₊
    let V := ⌊Real.log x ^ 2⌋₊
    let Y : ℝ := Real.log x ^ (44 / 100 : ℝ)
    let z₀ : ℕ := ⌊x ^ (1 / (400 * u))⌋₊
    Real.exp 100 ≤ u ∧ (10 ^ 12 : ℝ) ≤ u ∧ 4 ≤ x ∧ 1000 ≤ Real.log x ∧
    Real.log u ≤ u / 100 ∧ 0 < Real.log u ∧
    Real.exp (10 ^ 9 : ℝ) ≤ Y ∧ Real.log Y = (44 / 100 : ℝ) * u ∧
    Real.exp 20 ≤ (z₀ : ℝ) ∧ 2 ≤ z₀ ∧ (z₀ : ℝ) ≤ x ^ (1 / (400 * u)) ∧
    5000 * Real.log Y ≤ Real.log (z₀ : ℝ) ∧
    (1 / Real.log (z₀ : ℝ)) * (2 * (Real.log (4 * Y)) ^ 2 + 40) ≤ 1 / ((4 * Y) * Real.sqrt (4 * Y)) ∧
    Real.exp 20 ≤ (N : ℝ) ∧
    Real.log (Real.log (N : ℝ)) ≤ u ∧
    Real.log (Real.log (z₀ : ℝ)) ≤ u ∧
    u - Real.log u - 7 ≤ Real.log (Real.log (z₀ : ℝ)) ∧
    1 ≤ V ∧ ∑ v ∈ Finset.Icc 1 V, (1 : ℝ) / (v : ℝ) ≤ 3 * u := by
  intro u N V Y z₀
  have hlogx_ge : Real.exp (Real.exp (100 : ℝ)) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx; rwa [Real.log_exp] at this
  have hu_ge100 : Real.exp (100 : ℝ) ≤ u := by
    have := Real.log_le_log (Real.exp_pos _) hlogx_ge; rwa [Real.log_exp] at this
  have hu_ge30 : Real.exp (30 : ℝ) ≤ u :=
    (Real.exp_le_exp.mpr (by norm_num : (30 : ℝ) ≤ 100)).trans hu_ge100
  have hexp30 : (10 ^ 12 : ℝ) ≤ Real.exp (30 : ℝ) := by
    have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have h30 : (2.7 : ℝ) ^ 30 ≤ Real.exp 1 ^ 30 := pow_le_pow_left₀ (by norm_num) he1 30
    rw [← Real.exp_nat_mul] at h30; norm_num at h30 ⊢; linarith only [h30]
  have hu_big : (10 ^ 12 : ℝ) ≤ u := hexp30.trans hu_ge30
  have hu_pos : 0 < u := by linarith only [hu_big]
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos _) hlogx_ge
  have hlogx_eq : Real.log x = Real.exp u := (Real.exp_log hlogx_pos).symm
  have hlogx_ge1000 : 1000 ≤ Real.log x := by
    have h1 : (1000 : ℝ) ≤ Real.exp (100 : ℝ) := by linarith only [hexp30, Real.exp_le_exp.mpr (by norm_num : (30 : ℝ) ≤ 100)]
    have h2 : (1000 : ℝ) ≤ Real.exp (Real.exp (100 : ℝ)) := by linarith only [h1, Real.add_one_le_exp (Real.exp (100 : ℝ))]
    linarith only [h2, hlogx_ge]
  have hx_ge4 : 4 ≤ x := by
    have h1 : Real.log x ≤ x := by linarith only [Real.log_le_sub_one_of_pos (by linarith only [Real.exp_pos (Real.exp (Real.exp (100 : ℝ))), hx] : 0 < x)]
    linarith only [h1, hlogx_ge1000]
  have hx_pos : 0 < x := by linarith only [hx_ge4]
  have hlogu_le : Real.log u ≤ u / 100 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < u / 1000 by positivity)
    have hlog1000 : Real.log 1000 ≤ 7 := by
      have h1000 : (1000 : ℝ) ≤ Real.exp 7 := by
        have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        have h7 := pow_le_pow_left₀ (by norm_num) he1 7
        rw [← Real.exp_nat_mul] at h7; norm_num at h7 ⊢; linarith only [h7]
      calc Real.log 1000 ≤ Real.log (Real.exp 7) := Real.log_le_log (by norm_num) h1000
        _ = 7 := Real.log_exp 7
    rw [Real.log_div hu_pos.ne' (by norm_num)] at h1
    linarith only [h1, hlog1000, hu_big]
  have hlogu_pos : 0 < Real.log u := Real.log_pos (by linarith only [hu_big])
  have hY_pos : 0 < Y := Real.rpow_pos_of_pos hlogx_pos _
  have hlogY : Real.log Y = (44 / 100 : ℝ) * u := by
    dsimp only [Y, u]; rw [Real.log_rpow hlogx_pos]
  have hY_ge : Real.exp (10 ^ 9 : ℝ) ≤ Y := by
    rw [← Real.exp_log hY_pos, hlogY]; apply Real.exp_le_exp.mpr; linarith only [hu_big]
  have hlog_z0_raw : Real.log (x ^ (1 / (400 * u))) = Real.log x / (400 * u) := by
    rw [Real.log_rpow hx_pos]; ring
  have hlogx_div_400u : Real.exp (u / 2) ≤ Real.log x / (400 * u) := by
    rw [hlogx_eq, le_div_iff₀ (by positivity)]
    have h1 : 400 * u ≤ Real.exp (u / 2) := by
      have hdom := exp_dom_pow4 (t := u / 2) (by linarith only [hu_pos])
      have hu3 : (10 ^ 12 : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by positivity) hu_big 3
      have hrew : (u / 2) ^ 4 / 24 = (1 / 384 : ℝ) * u * u ^ 3 := by ring
      have hu4 : 400 * u ≤ (u / 2) ^ 4 / 24 := by
        rw [hrew]; nlinarith only [hu3, hu_pos]
      linarith only [hdom, hu4]
    have h2 : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by rw [← Real.exp_add]; congr 1; ring
    nlinarith only [h1, h2, Real.exp_pos (u / 2)]
  have hxz0_ge : 2 * Real.exp (20 : ℝ) ≤ x ^ (1 / (400 * u)) := by
    rw [← Real.exp_log (Real.rpow_pos_of_pos hx_pos _), hlog_z0_raw]
    have h1 : (22 : ℝ) ≤ Real.exp (u / 2) := by
      linarith only [Real.add_one_le_exp (u / 2), hu_big]
    have h2 : 2 * Real.exp 20 ≤ Real.exp 22 := by
      have he2 : (2 : ℝ) ≤ Real.exp 2 := by linarith only [Real.add_one_le_exp (2 : ℝ)]
      calc 2 * Real.exp 20 ≤ Real.exp 2 * Real.exp 20 := mul_le_mul_of_nonneg_right he2 (Real.exp_pos _).le
        _ = Real.exp 22 := by rw [← Real.exp_add]; norm_num
    exact h2.trans (Real.exp_le_exp.mpr (h1.trans hlogx_div_400u))
  have hz0_ge_half : (1 / 2 : ℝ) * x ^ (1 / (400 * u)) ≤ (z₀ : ℝ) := by
    have h1 : x ^ (1 / (400 * u)) - 1 < (z₀ : ℝ) := Nat.sub_one_lt_floor _
    have h2 : (2 : ℝ) ≤ x ^ (1 / (400 * u)) := by linarith only [hxz0_ge, Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 20)]
    linarith only [h1, h2]
  have hz0_le : (z₀ : ℝ) ≤ x ^ (1 / (400 * u)) := Nat.floor_le (Real.rpow_nonneg hx_pos.le _)
  have hz0_ge_exp20 : Real.exp 20 ≤ (z₀ : ℝ) := by linarith only [hz0_ge_half, hxz0_ge]
  have hz0_ge2 : 2 ≤ z₀ := by
    have : (2 : ℝ) ≤ (z₀ : ℝ) := by linarith only [hz0_ge_exp20, Real.add_one_le_exp (20 : ℝ)]
    exact_mod_cast this
  have hz0_pos : (0 : ℝ) < (z₀ : ℝ) := by positivity
  have hlog_z0_lo : Real.log x / (400 * u) - 1 ≤ Real.log (z₀ : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hz0_ge_half
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx_pos _).ne', hlog_z0_raw] at h1
    have hloghalf : (-1 : ℝ) ≤ Real.log (1 / 2) := by
      rw [one_div, Real.log_inv]
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [h1, hloghalf]
  have hlog_z0_hi : Real.log (z₀ : ℝ) ≤ Real.log x / (400 * u) := by
    have h1 := Real.log_le_log hz0_pos hz0_le; rwa [hlog_z0_raw] at h1
  have hlog_z0_ge_half : Real.log x / (800 * u) ≤ Real.log (z₀ : ℝ) := by
    have h1 : (2 : ℝ) ≤ Real.log x / (400 * u) := by linarith only [hlogx_div_400u, Real.add_one_le_exp (u / 2), hu_big]
    have h2 : Real.log x / (800 * u) = (1 / 2 : ℝ) * (Real.log x / (400 * u)) := by ring
    linarith only [h1, h2, hlog_z0_lo]
  have hYZ : 5000 * Real.log Y ≤ Real.log (z₀ : ℝ) := by
    rw [hlogY]
    have h1 : 5000 * (44 / 100 : ℝ) * u ≤ Real.exp (u / 2) / 2 := by
      have hdom := exp_dom_pow4 (t := u / 2) (by linarith only [hu_pos])
      have hu3 : (10 ^ 12 : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by positivity) hu_big 3
      have hrew : (u / 2) ^ 4 / 48 = (1 / 768 : ℝ) * u * u ^ 3 := by ring
      have hu4 : 5000 * (44 / 100 : ℝ) * u ≤ (u / 2) ^ 4 / 48 := by
        rw [hrew]; nlinarith only [hu3, hu_pos]
      linarith only [hdom, hu4]
    have h2 : Real.log x / (800 * u) = (1 / 2 : ℝ) * (Real.log x / (400 * u)) := by ring
    linarith only [h1, h2, hlogx_div_400u, hlog_z0_ge_half]
  have hlip : (1 / Real.log (z₀ : ℝ)) * (2 * (Real.log (4 * Y)) ^ 2 + 40) ≤
      1 / ((4 * Y) * Real.sqrt (4 * Y)) := by
    have h4Y_pos : 0 < 4 * Y := by positivity
    have hlog4Y : Real.log (4 * Y) ≤ u := by
      rw [Real.log_mul (by norm_num) hY_pos.ne', hlogY]
      have hlog4 : Real.log 4 ≤ 4 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith only [hlog4, hu_big]
    have hnum_le : 2 * (Real.log (4 * Y)) ^ 2 + 40 ≤ 3 * u ^ 2 := by
      have hnn : 0 ≤ Real.log (4 * Y) := Real.log_nonneg (by linarith only [hY_ge, Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 10 ^ 9)])
      have hsq := sq_le_sq' (by linarith only [hnn, hu_pos]) hlog4Y
      have hu2 : 40 ≤ u ^ 2 := by nlinarith only [hu_big]
      linarith only [hsq, hu2]
    have h4Y_pow : (4 * Y) * Real.sqrt (4 * Y) ≤ 8 * Real.exp ((66 / 100 : ℝ) * u) := by
      have hsq : Real.sqrt (4 * Y) = 2 * Real.sqrt Y := by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
      rw [hsq]
      have hY32 : Y * Real.sqrt Y = Real.exp ((66 / 100 : ℝ) * u) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hY_pos.le (by norm_num)]
        dsimp only [Y]; rw [← Real.rpow_mul hlogx_pos.le, Real.rpow_def_of_pos hlogx_pos]
        congr 1; dsimp only [u]; ring
      linarith only [hY32]
    have hprod_le : (2 * (Real.log (4 * Y)) ^ 2 + 40) * ((4 * Y) * Real.sqrt (4 * Y)) ≤ Real.log (z₀ : ℝ) := by
      have h1 : (3 * u ^ 2) * (8 * Real.exp ((66 / 100 : ℝ) * u)) ≤ Real.exp u / (800 * u) := by
        rw [le_div_iff₀ (by positivity)]
        have hdom := exp_dom_pow4 (t := (34 / 100 : ℝ) * u) (by linarith only [hu_pos])
        have h34 : 19200 * u ^ 3 ≤ ((34 / 100 : ℝ) * u) ^ 4 / 24 := by
          have hrew : ((34 / 100 : ℝ) * u) ^ 4 / 24 = ((34 / 100 : ℝ) ^ 4 / 24) * u * u ^ 3 := by ring
          have hu3 : 0 ≤ u ^ 3 := pow_nonneg hu_pos.le 3
          have hbig : (19200 : ℝ) ≤ ((34 / 100 : ℝ) ^ 4 / 24) * u := by linarith only [hu_big]
          rw [hrew]; nlinarith only [hbig, hu3]
        have hsplit : Real.exp ((66 / 100 : ℝ) * u) * Real.exp ((34 / 100 : ℝ) * u) = Real.exp u := by
          rw [← Real.exp_add]; congr 1; ring
        have hmul := mul_le_mul_of_nonneg_left (h34.trans hdom) (Real.exp_pos ((66 / 100 : ℝ) * u)).le
        linarith only [hmul, hsplit, show (3 * u ^ 2) * (8 * Real.exp ((66 / 100 : ℝ) * u)) * (800 * u) =
            Real.exp ((66 / 100 : ℝ) * u) * (19200 * u ^ 3) by ring]
      have h2 : (2 * (Real.log (4 * Y)) ^ 2 + 40) * ((4 * Y) * Real.sqrt (4 * Y)) ≤
          (3 * u ^ 2) * (8 * Real.exp ((66 / 100 : ℝ) * u)) :=
        mul_le_mul hnum_le h4Y_pow (by positivity) (by positivity)
      rw [← hlogx_eq] at h1
      linarith only [h1, h2, hlog_z0_ge_half]
    have hlogz_pos : 0 < Real.log (z₀ : ℝ) := by
      have : (0 : ℝ) < Real.log x / (800 * u) := by positivity
      linarith only [this, hlog_z0_ge_half]
    rw [one_div_mul_eq_div, div_le_div_iff₀ hlogz_pos (by positivity)]
    linarith only [hprod_le]
  have hN_exp20 : Real.exp 20 ≤ (N : ℝ) := by
    have h1 : x - 1 < (N : ℝ) := Nat.sub_one_lt_floor x
    have h2 : Real.exp 20 + 1 ≤ x := by
      have h21 : (21 : ℝ) ≤ Real.exp (Real.exp 100) := by
        have h100 : (30 : ℝ) ≤ Real.exp 100 := by linarith only [Real.add_one_le_exp (100 : ℝ)]
        linarith only [h100, Real.add_one_le_exp (Real.exp 100)]
      have hx21 : Real.exp 21 ≤ x := (Real.exp_le_exp.mpr h21).trans hx
      have he20 : Real.exp 20 + 1 ≤ Real.exp 21 := by
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
        have h1' : Real.exp 20 * 2 ≤ Real.exp 21 := by
          calc Real.exp 20 * 2 ≤ Real.exp 20 * Real.exp 1 := mul_le_mul_of_nonneg_left he1 (Real.exp_pos _).le
            _ = Real.exp 21 := by rw [← Real.exp_add]; norm_num
        linarith only [h1', Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 20)]
      linarith only [hx21, he20]
    linarith only [h1, h2]
  have hloglog_N : Real.log (Real.log (N : ℝ)) ≤ u :=
    Real.log_le_log (Real.log_pos (by linarith only [hN_exp20, Real.add_one_le_exp (20 : ℝ)]))
      (Real.log_le_log (by linarith only [hN_exp20, Real.exp_pos (20 : ℝ)]) (Nat.floor_le hx_pos.le))
  have hloglog_z0_up : Real.log (Real.log (z₀ : ℝ)) ≤ u := by
    have h1 : Real.log (z₀ : ℝ) ≤ Real.log x := hlog_z0_hi.trans (div_le_self hlogx_pos.le (by linarith only [hu_big]))
    have hlogz_pos : 0 < Real.log (z₀ : ℝ) := by
      have : (0 : ℝ) < Real.log x / (800 * u) := by positivity
      linarith only [this, hlog_z0_ge_half]
    exact Real.log_le_log hlogz_pos h1
  have hloglog_z0_lo : u - Real.log u - 7 ≤ Real.log (Real.log (z₀ : ℝ)) := by
    have h1 := Real.log_le_log (by positivity) hlog_z0_ge_half
    rw [Real.log_div hlogx_pos.ne' (by positivity), Real.log_mul (by norm_num) hu_pos.ne'] at h1
    have hlog800 : Real.log 800 ≤ 7 := by
      have h800 : (800 : ℝ) ≤ Real.exp 7 := by
        have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        have h7 := pow_le_pow_left₀ (by norm_num) he1 7
        rw [← Real.exp_nat_mul] at h7; norm_num at h7 ⊢; linarith only [h7]
      calc Real.log 800 ≤ Real.log (Real.exp 7) := Real.log_le_log (by norm_num) h800
        _ = 7 := Real.log_exp 7
    dsimp only [u] at h1 ⊢; linarith only [h1, hlog800]
  have hV_ge1 : 1 ≤ V := Nat.le_floor (by
    have h1 : (1 : ℝ) ≤ Real.log x ^ 2 := by nlinarith only [hlogx_ge1000]
    exact_mod_cast h1)
  have hharm_V : ∑ v ∈ Finset.Icc 1 V, (1 : ℝ) / (v : ℝ) ≤ 3 * u := by
    have h1 := I.harmonic_le_one_add_log V hV_ge1
    have h2 : Real.log (V : ℝ) ≤ 2 * u := by
      calc Real.log (V : ℝ) ≤ Real.log (Real.log x ^ 2) :=
            Real.log_le_log (by exact_mod_cast hV_ge1) (Nat.floor_le (sq_nonneg _))
        _ = 2 * u := by rw [Real.log_pow]; push_cast; rfl
    linarith only [h1, h2, hu_big]
  exact ⟨hu_ge100, hu_big, hx_ge4, hlogx_ge1000, hlogu_le, hlogu_pos, hY_ge, hlogY,
    hz0_ge_exp20, hz0_ge2, hz0_le, hYZ, hlip, hN_exp20, hloglog_N, hloglog_z0_up,
    hloglog_z0_lo, hV_ge1, hharm_V⟩

private lemma main_H2_splus_rel (I : PartDInputs) {x Y : ℝ} {z₀ d₀ v₁ v₂ : ℕ}
    (hx : 4 ≤ x) (_hlogx_pos : 0 < Real.log x)
    (hu_big : (10 ^ 12 : ℝ) ≤ Real.log (Real.log x))
    (hY_ge : Real.exp (10 ^ 9 : ℝ) ≤ Y)
    (hlogY : Real.log Y = (44 / 100 : ℝ) * Real.log (Real.log x))
    (hz0_ge_exp20 : Real.exp 20 ≤ (z₀ : ℝ)) (hz0_ge2 : 2 ≤ z₀)
    (hz0_le : (z₀ : ℝ) ≤ x ^ (1 / (400 * Real.log (Real.log x))))
    (hN_exp20 : Real.exp 20 ≤ ((⌊x⌋₊ : ℕ) : ℝ))
    (hloglog_N : Real.log (Real.log ((⌊x⌋₊ : ℕ) : ℝ)) ≤ Real.log (Real.log x))
    (hloglog_z0_up : Real.log (Real.log (z₀ : ℝ)) ≤ Real.log (Real.log x))
    (hloglog_z0_lo : Real.log (Real.log x) - Real.log (Real.log (Real.log x)) - 7 ≤ Real.log (Real.log (z₀ : ℝ)))
    (hd_up : ∀ d : ℕ, Squarefree d → 2 ≤ d → (d : ℝ) ≤ Y →
      ∑ q ∈ (Finset.Icc 1 z₀).filter Nat.Prime, (I.chiNegDInt d q : ℝ) / (q : ℝ) ≤ Real.log (Real.log (4 * Y) + 3) + 9)
    (hd_lo_good : ∀ d : ℕ, Squarefree d → 2 ≤ d → (d : ℝ) ≤ Y → d ≠ d₀ →
      -(2 * Real.log (Real.log Y) + 200) ≤ ∑ q ∈ (Finset.Icc 1 z₀).filter Nat.Prime, (I.chiNegDInt d q : ℝ) / (q : ℝ))
    (hd_lo_bad : Squarefree d₀ → 2 ≤ d₀ → (d₀ : ℝ) ≤ Y →
      -(3 / 2 : ℝ) * Real.log (4 * (d₀ : ℝ)) - 10 ≤ ∑ q ∈ (Finset.Icc 1 z₀).filter Nat.Prime, (I.chiNegDInt d₀ q : ℝ) / (q : ℝ))
    (hv1 : 1 ≤ v₁) (hv2 : 1 ≤ v₂) (hns : ¬ IsSquare (v₁ * v₂))
    (hD_leY : ((v₁ * v₂ : ℕ) : ℝ) ≤ Y) :
    let u := Real.log (Real.log x)
    let N := ⌊x⌋₊
    let D := v₁ * v₂
    let d := I.sqfreePart D
    let Lplus := (Finset.Icc 3 z₀).filter (fun p => p.Prime ∧ ¬ p ∣ D ∧ jacobiSym (-(D : ℤ)) p = 1)
    let Lminus := (Finset.Icc 3 z₀).filter (fun p => p.Prime ∧ ¬ p ∣ D ∧ jacobiSym (-(D : ℤ)) p = -1)
    let Splus := ∑ p ∈ Lplus, (1 : ℝ) / (p : ℝ)
    Squarefree d ∧ 2 ≤ d ∧ (d : ℝ) ≤ Y ∧
    Splus ≤ (1 / 2 : ℝ) * u + Real.log u + 70 ∧
    ∑ p ∈ ((Finset.Icc 1 N).filter Nat.Prime) \ (Lplus ∪ Lminus), (1 : ℝ) / (p : ℝ) ≤ 2 * Real.log u + 120 ∧
    (d ≠ d₀ → (1 / 2 : ℝ) * u - 3 * Real.log u - 125 ≤ Splus) ∧
    (d = d₀ → (1 / 2 : ℝ) * u - (3 / 4 : ℝ) * Real.log (4 * (d₀ : ℝ)) - 2 * Real.log u - 30 ≤ Splus) := by
  intro u N D d Lplus Lminus Splus
  have hu_pos : 0 < u := by linarith only [hu_big]
  have hY_pos : 0 < Y := lt_of_lt_of_le (Real.exp_pos _) hY_ge
  have hD_pos : 0 < D := Nat.mul_pos hv1 hv2
  have hd_sf : Squarefree d := I.sqfreePart_squarefree D
  have hd_ge2 : 2 ≤ d := I.two_le_sqfreePart_of_not_isSquare hD_pos hns
  have hd_leD : d ≤ D := Nat.le_of_dvd hD_pos (I.sqfreePart_dvd hD_pos)
  have hd_leY : (d : ℝ) ≤ Y := (Nat.cast_le.mpr hd_leD).trans hD_leY
  have hD_ge2 : 2 ≤ D := hd_ge2.trans hd_leD
  have hmert_N_up := I.mertens_upper_exact hN_exp20
  have hmert_z0_up := I.mertens_upper_exact hz0_ge_exp20
  have hmert_z0_lo := I.mertens_lower_Icc z₀ hz0_ge2
  set Pz_all := (Finset.Icc 1 z₀).filter Nat.Prime
  set Pz := (Finset.Icc 3 z₀).filter (fun p => p.Prime ∧ ¬ p ∣ D)
  have hPz_chi : ∀ p ∈ Pz, jacobiSym (-(D : ℤ)) p = I.chiNegDInt d p ∧
      (jacobiSym (-(D : ℤ)) p = 1 ∨ jacobiSym (-(D : ℤ)) p = -1) := by
    intro p hp
    have hm := Finset.mem_filter.mp hp
    have hp3 : 3 ≤ p := (Finset.mem_Icc.mp hm.1).1
    have hpp : p.Prime := hm.2.1
    have hpD : ¬ p ∣ D := hm.2.2
    have hodd : Odd p := hpp.odd_of_ne_two (by omega)
    have hJeq : jacobiSym (-(D : ℤ)) p = jacobiSym (-(d : ℤ)) p := I.jacobiSym_neg_eq_sqfreePart hD_pos hpp hpD
    have heq : jacobiSym (-(D : ℤ)) p = I.chiNegDInt d p := by
      rw [hJeq, I.chiNegDInt_eq_jacobiSym_neg hd_sf hodd]
    have hgcd : Int.gcd (-(d : ℤ)) p = 1 := by
      have hnd : ¬ p ∣ d := fun hpd => hpD (hpd.trans (I.sqfreePart_dvd hD_pos))
      have hcop : Nat.Coprime d p := (hpp.coprime_iff_not_dvd.mpr hnd).symm
      simpa [Int.gcd, Int.natAbs_neg, Int.natAbs_natCast] using hcop.gcd_eq_one
    exact ⟨heq, hJeq ▸ jacobiSym.eq_one_or_neg_one hgcd⟩
  have hSplus_eq : Splus =
      (1 / 2 : ℝ) * (∑ p ∈ Pz, (1 : ℝ) / (p : ℝ)) +
      (1 / 2 : ℝ) * (∑ p ∈ Pz, (I.chiNegDInt d p : ℝ) / (p : ℝ)) := by
    have hLplus_eq : Lplus = Pz.filter (fun p => jacobiSym (-(D : ℤ)) p = 1) := by
      ext p; simp only [Lplus, Pz, Finset.mem_filter]; tauto
    dsimp only [Splus]
    rw [hLplus_eq, Finset.sum_filter, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hchi, hpm⟩ := hPz_chi p hp
    rcases hpm with h1 | hm1
    · rw [if_pos h1, ← hchi, h1]; push_cast; ring
    · rw [if_neg (by omega), ← hchi, hm1]; push_cast; ring
  have hD_pf_bd : ∑ p ∈ D.primeFactors, (1 : ℝ) / (p : ℝ) ≤ Real.log u + 6 := by
    have h1 := sum_inv_primeFactors_le I hD_ge2
    have h2 : Real.log (D : ℝ) + 2 ≤ u := by
      have hlogD : Real.log (D : ℝ) ≤ (44 / 100 : ℝ) * u := by
        rw [← hlogY]; exact Real.log_le_log (by positivity) hD_leY
      linarith only [hlogD, hu_big]
    have h3 : Real.log (Real.log (D : ℝ) + 2) ≤ Real.log u :=
      Real.log_le_log (by linarith only [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D) : (1 : ℝ) ≤ (D : ℝ))]) h2
    linarith only [h1, h3]
  have hPz_diff_bd : ∑ p ∈ Pz_all \ Pz, (1 : ℝ) / (p : ℝ) ≤ Real.log u + 7 := by
    have hsub : Pz_all \ Pz ⊆ insert 2 D.primeFactors := by
      intro p hp
      have hm := Finset.mem_sdiff.mp hp
      have hf := Finset.mem_filter.mp hm.1
      have hpp : p.Prime := hf.2
      by_cases hp2 : p = 2
      · subst hp2; exact Finset.mem_insert_self _ _
      · have hp3 : 3 ≤ p := by have := hpp.two_le; omega
        have hpd : p ∣ D := by
          by_contra hnd
          exact hm.2 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, (Finset.mem_Icc.mp hf.1).2⟩, hpp, hnd⟩)
        exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hpp, hpd, hD_pos.ne'⟩)
    have hins : ∑ p ∈ insert 2 D.primeFactors, (1 : ℝ) / (p : ℝ) ≤ (1 : ℝ) / 2 + ∑ p ∈ D.primeFactors, (1 : ℝ) / (p : ℝ) := by
      by_cases h2 : 2 ∈ D.primeFactors
      · rw [Finset.insert_eq_of_mem h2]; linarith
      · rw [Finset.sum_insert h2]; norm_num
    calc ∑ p ∈ Pz_all \ Pz, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ insert 2 D.primeFactors, (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => by positivity
      _ ≤ (1 : ℝ) / 2 + ∑ p ∈ D.primeFactors, (1 : ℝ) / (p : ℝ) := hins
      _ ≤ Real.log u + 7 := by linarith only [hD_pf_bd]
  have hPz_sub : Pz ⊆ Pz_all := fun p hp =>
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1; omega,
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩, (Finset.mem_filter.mp hp).2.1⟩
  have hPz_sum_diff : |∑ p ∈ Pz_all, (I.chiNegDInt d p : ℝ) / (p : ℝ) -
      ∑ p ∈ Pz, (I.chiNegDInt d p : ℝ) / (p : ℝ)| ≤ Real.log u + 7 := by
    rw [← Finset.sum_sdiff hPz_sub, add_sub_cancel_right]
    calc |∑ p ∈ Pz_all \ Pz, (I.chiNegDInt d p : ℝ) / (p : ℝ)|
        ≤ ∑ p ∈ Pz_all \ Pz, |(I.chiNegDInt d p : ℝ) / (p : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ Pz_all \ Pz, (1 : ℝ) / (p : ℝ) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p)]
          have h1 : |(I.chiNegDInt d p : ℝ)| ≤ 1 := by
            rcases I.chiNegDInt_values d p with h | h | h <;> simp [h]
          exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) p)
      _ ≤ Real.log u + 7 := hPz_diff_bd
  have hPz_lo : u - 2 * Real.log u - 16 ≤ ∑ p ∈ Pz, (1 : ℝ) / (p : ℝ) := by
    have h1 : ∑ p ∈ Pz_all, (1 : ℝ) / (p : ℝ) =
        (∑ p ∈ Pz_all \ Pz, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ Pz, (1 : ℝ) / (p : ℝ) :=
      (Finset.sum_sdiff hPz_sub).symm
    linarith only [h1, hmert_z0_lo, hloglog_z0_lo, hPz_diff_bd]
  have hPz_up : ∑ p ∈ Pz, (1 : ℝ) / (p : ℝ) ≤ u + 90 := by
    have h1 : ∑ p ∈ Pz, (1 : ℝ) / (p : ℝ) ≤ ∑ p ∈ Pz_all, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hPz_sub fun p _ _ => by positivity
    linarith only [h1, hmert_z0_up, hloglog_z0_up]
  have hchi_up : ∑ p ∈ Pz_all, (I.chiNegDInt d p : ℝ) / (p : ℝ) ≤ Real.log u + 12 := by
    have h1 := hd_up d hd_sf hd_ge2 hd_leY
    have h2 : Real.log (4 * Y) + 3 ≤ u := by
      rw [Real.log_mul (by norm_num) hY_pos.ne', hlogY]
      have hlog4 : Real.log 4 ≤ 4 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith only [hlog4, hu_big]
    have h3 : Real.log (Real.log (4 * Y) + 3) ≤ Real.log u :=
      Real.log_le_log (by linarith only [Real.log_nonneg (by linarith only [hY_ge, Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 10 ^ 9)] : (1 : ℝ) ≤ 4 * Y)]) h2
    linarith only [h1, h3]
  have hSplus_up : Splus ≤ (1 / 2 : ℝ) * u + Real.log u + 70 := by
    have habs := abs_le.mp hPz_sum_diff
    linarith only [hSplus_eq, hPz_up, hchi_up, habs.1, habs.2]
  have hcomp_bd : ∑ p ∈ ((Finset.Icc 1 N).filter Nat.Prime) \ (Lplus ∪ Lminus), (1 : ℝ) / (p : ℝ) ≤
      2 * Real.log u + 120 := by
    have hU_eq : Lplus ∪ Lminus = Pz := by
      ext p; simp only [Finset.mem_union, Lplus, Lminus, Pz, Finset.mem_filter]
      constructor
      · rintro (⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩) <;> exact ⟨h1, h2, h3⟩
      · intro hp
        rcases (hPz_chi p (Finset.mem_filter.mpr hp)).2 with h1 | hm1
        · exact Or.inl ⟨hp.1, hp.2.1, hp.2.2, h1⟩
        · exact Or.inr ⟨hp.1, hp.2.1, hp.2.2, hm1⟩
    rw [hU_eq]
    have hz0_leN : z₀ ≤ N := Nat.le_floor (hz0_le.trans (by
      calc x ^ (1 / (400 * u)) ≤ x ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hx]) (by
              rw [div_le_one (by positivity)]; linarith only [hu_big])
        _ = x := Real.rpow_one x))
    have hPz_subN : Pz ⊆ (Finset.Icc 1 N).filter Nat.Prime := fun p hp =>
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1; omega,
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2.trans hz0_leN⟩, (Finset.mem_filter.mp hp).2.1⟩
    have hdiff_eq : (∑ p ∈ ((Finset.Icc 1 N).filter Nat.Prime) \ Pz, (1 : ℝ) / (p : ℝ)) +
        ∑ p ∈ Pz, (1 : ℝ) / (p : ℝ) = ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_sdiff hPz_subN
    linarith only [hdiff_eq, hmert_N_up, hloglog_N, hPz_lo]
  refine ⟨hd_sf, hd_ge2, hd_leY, hSplus_up, hcomp_bd, ?_, ?_⟩
  · intro hne
    have h1 := hd_lo_good d hd_sf hd_ge2 hd_leY hne
    have hloglogY : Real.log (Real.log Y) ≤ Real.log u := by
      rw [hlogY]; exact Real.log_le_log (by positivity) (by linarith only [hu_pos])
    have habs := abs_le.mp hPz_sum_diff
    linarith only [hSplus_eq, hPz_lo, h1, hloglogY, habs.1, habs.2]
  · intro heq
    subst heq
    have h1 := hd_lo_bad hd_sf hd_ge2 hd_leY
    have habs := abs_le.mp hPz_sum_diff
    linarith only [hSplus_eq, hPz_lo, h1, habs.1, habs.2]

private lemma main_H2_case2_err {x : ℝ} {z₀ K Msel V : ℕ} {pairSmall : Finset (ℕ × ℕ)}
    (hx : 4 ≤ x) (hlogx_ge1000 : 1000 ≤ Real.log x)
    (hu_big : (10 ^ 12 : ℝ) ≤ Real.log (Real.log x))
    (hz0_ge2 : 2 ≤ z₀) (hz0_le : (z₀ : ℝ) ≤ x ^ (1 / (400 * Real.log (Real.log x))))
    (hK_def : K = ⌊2 * Real.log (Real.log x)⌋₊)
    (hMsel_def : Msel = ⌊10 * Real.log (Real.log x)⌋₊)
    (hV_def : V = ⌊Real.log x ^ 2⌋₊)
    (hsub : pairSmall ⊆ Finset.Icc 1 V ×ˢ Finset.Icc 1 V) :
    let Y : ℝ := Real.log x ^ (44 / 100 : ℝ)
    let alpha : ℝ := 1 - (2 : ℝ) ^ (-(1 : ℝ) / 3)
    (pairSmall.card : ℝ) *
      (50 * Y ^ (1 / 2 : ℝ) * (2 : ℝ) ^ K * ((z₀ : ℝ) ^ K) * ((z₀ : ℝ) ^ (4 * Msel)) * (Real.sqrt x + 1)) ≤
      x / Real.log x ^ alpha := by
  intro Y alpha
  set u := Real.log (Real.log x)
  have hx_pos : 0 < x := by linarith only [hx]
  have hlogx_pos : 0 < Real.log x := by linarith only [hlogx_ge1000]
  have hu_pos : 0 < u := by linarith only [hu_big]
  have hz0_pos : (0 : ℝ) < (z₀ : ℝ) := by positivity
  have hlogx_eq : Real.log x = Real.exp u := (Real.exp_log hlogx_pos).symm
  have hlog2_hi : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have halpha := alpha_bounds
  have hps_card : (pairSmall.card : ℝ) ≤ Real.log x ^ 4 := by
    have h1 : pairSmall.card ≤ V * V := by
      have := Finset.card_le_card hsub; rw [Finset.card_product, Nat.card_Icc] at this; simpa using this
    have hV_le : (V : ℝ) ≤ Real.log x ^ 2 := hV_def ▸ Nat.floor_le (sq_nonneg _)
    calc (pairSmall.card : ℝ) ≤ (V : ℝ) * (V : ℝ) := by exact_mod_cast h1
      _ ≤ Real.log x ^ 2 * Real.log x ^ 2 := mul_le_mul hV_le hV_le (Nat.cast_nonneg V) (sq_nonneg _)
      _ = Real.log x ^ 4 := by ring
  have hY12 : Y ^ (1 / 2 : ℝ) ≤ Real.log x := by
    dsimp only [Y]; rw [← Real.rpow_mul hlogx_pos.le]
    calc Real.log x ^ ((44 / 100 : ℝ) * (1 / 2 : ℝ)) ≤ Real.log x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogx_ge1000]) (by norm_num)
      _ = Real.log x := Real.rpow_one _
  have hK_le : (K : ℝ) ≤ 2 * u := hK_def ▸ Nat.floor_le (by positivity)
  have hM_le : (Msel : ℝ) ≤ 10 * u := hMsel_def ▸ Nat.floor_le (by positivity)
  have h2K : (2 : ℝ) ^ K ≤ Real.log x ^ 2 := by
    calc (2 : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log 2) := by
          rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ K), Real.log_pow]
      _ ≤ Real.exp (2 * u) := Real.exp_le_exp.mpr (by nlinarith only [hK_le, hlog2_hi, Nat.cast_nonneg (α := ℝ) K])
      _ = Real.log x ^ 2 := by rw [hlogx_eq, show (2 : ℝ) * u = ((2 : ℕ) : ℝ) * u by norm_num, Real.exp_nat_mul]
  have hzK : (z₀ : ℝ) ^ K ≤ x ^ (1 / 200 : ℝ) := by
    calc (z₀ : ℝ) ^ K ≤ (x ^ (1 / (400 * u))) ^ K := pow_le_pow_left₀ hz0_pos.le hz0_le K
      _ = x ^ ((K : ℝ) / (400 * u)) := by
          rw [← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx_pos.le]; congr 1; ring
      _ ≤ x ^ (1 / 200 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx]) (by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hK_le])
  have hzM : (z₀ : ℝ) ^ (4 * Msel) ≤ x ^ (1 / 10 : ℝ) := by
    calc (z₀ : ℝ) ^ (4 * Msel) ≤ (x ^ (1 / (400 * u))) ^ (4 * Msel) := pow_le_pow_left₀ hz0_pos.le hz0_le _
      _ = x ^ (((4 * Msel : ℕ) : ℝ) / (400 * u)) := by
          rw [← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx_pos.le]; congr 1; ring
      _ ≤ x ^ (1 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx]) (by
          push_cast; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hM_le])
  have hsq1 : Real.sqrt x + 1 ≤ 2 * x ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    have : (1 : ℝ) ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith only [hx]) (by norm_num)
    linarith only [this]
  have hlogx_pow8 : 100 * Real.log x ^ 8 ≤ x ^ (79 / 200 : ℝ) := by
    have h1 : Real.log x ≤ 40 * x ^ (1 / 40 : ℝ) := by
      have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (1 / 40 : ℝ))
      rw [Real.log_rpow hx_pos] at this; linarith only [this]
    have h2 : Real.log x ^ 8 ≤ 40 ^ 8 * x ^ (1 / 5 : ℝ) := by
      calc Real.log x ^ 8 ≤ (40 * x ^ (1 / 40 : ℝ)) ^ 8 := pow_le_pow_left₀ hlogx_pos.le h1 8
        _ = 40 ^ 8 * (x ^ (1 / 40 : ℝ)) ^ 8 := mul_pow _ _ _
        _ = 40 ^ 8 * x ^ (1 / 5 : ℝ) := by
            rw [← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx_pos.le]; congr 2; norm_num
    have h3 : 100 * (40 : ℝ) ^ 8 ≤ x ^ (39 / 200 : ℝ) := by
      have hlogc : Real.log (100 * (40 : ℝ) ^ 8) ≤ 40 := by
        have hc : 100 * (40 : ℝ) ^ 8 ≤ Real.exp 40 := by
          have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
          have h40 := pow_le_pow_left₀ (by norm_num) he1 40
          rw [← Real.exp_nat_mul] at h40; norm_num at h40 ⊢; linarith only [h40]
        calc Real.log (100 * (40 : ℝ) ^ 8) ≤ Real.log (Real.exp 40) := Real.log_le_log (by positivity) hc
          _ = 40 := Real.log_exp 40
      rw [Real.rpow_def_of_pos hx_pos, ← Real.exp_log (by positivity : (0 : ℝ) < 100 * (40 : ℝ) ^ 8)]
      exact Real.exp_le_exp.mpr (calc Real.log (100 * (40 : ℝ) ^ 8) ≤ 40 := hlogc
        _ ≤ Real.log x * (39 / 200 : ℝ) := by linarith only [hlogx_ge1000])
    have hmul : 100 * (40 ^ 8 * x ^ (1 / 5 : ℝ)) ≤ x ^ (39 / 200 : ℝ) * x ^ (1 / 5 : ℝ) := by
      have h1' := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hx_pos.le (1 / 5 : ℝ))
      linarith only [h1']
    have hadd : x ^ (39 / 200 : ℝ) * x ^ (1 / 5 : ℝ) = x ^ (79 / 200 : ℝ) := by
      rw [← Real.rpow_add hx_pos]; congr 1; norm_num
    linarith only [h2, hmul, hadd]
  have hlogx_alpha : Real.log x ^ alpha ≤ Real.log x := by
    calc Real.log x ^ alpha ≤ Real.log x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogx_ge1000]) (by dsimp only [alpha]; linarith only [halpha.2.1])
      _ = Real.log x := Real.rpow_one _
  have hprod_x : x ^ (1 / 200 : ℝ) * x ^ (1 / 10 : ℝ) * x ^ (1 / 2 : ℝ) * x ^ (79 / 200 : ℝ) = x := by
    rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos alpha)]
  calc (pairSmall.card : ℝ) *
          (50 * Y ^ (1 / 2 : ℝ) * (2 : ℝ) ^ K * ((z₀ : ℝ) ^ K) * ((z₀ : ℝ) ^ (4 * Msel)) * (Real.sqrt x + 1)) *
          Real.log x ^ alpha
      ≤ Real.log x ^ 4 *
          (50 * Real.log x * Real.log x ^ 2 * x ^ (1 / 200 : ℝ) * x ^ (1 / 10 : ℝ) * (2 * x ^ (1 / 2 : ℝ))) *
          Real.log x := by
        gcongr
    _ = (100 * Real.log x ^ 8) * (x ^ (1 / 200 : ℝ) * x ^ (1 / 10 : ℝ) * x ^ (1 / 2 : ℝ)) := by ring
    _ ≤ x ^ (79 / 200 : ℝ) * (x ^ (1 / 200 : ℝ) * x ^ (1 / 10 : ℝ) * x ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hlogx_pow8 (by positivity)
    _ = x := by linarith only [hprod_x]

private theorem main_H2 (I : PartDInputs) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in Filter.atTop,
      ({n : ℕ | 0 < n ∧ (n : ℝ) ≤ x ∧
        ∃ u₁ v₁ u₂ v₂ : ℕ, 0 < u₁ ∧ 0 < v₁ ∧ 0 < u₂ ∧ 0 < v₂ ∧
          v₁ ≤ Nat.floor (Real.log x ^ 2) ∧ v₂ ≤ Nat.floor (Real.log x ^ 2) ∧
          ¬ IsSquare (v₁ * v₂) ∧ n = u₁ ^ 2 * v₁ ^ 3 + u₂ ^ 2 * v₂ ^ 3}.ncard : ℝ) ≤
        x / Real.log x ^ (1 - (2 : ℝ) ^ (-(1 : ℝ) / 3)) * Real.log (Real.log x) ^ C := by
  refine ⟨10, by norm_num, ?_⟩
  set alpha : ℝ := 1 - (2 : ℝ) ^ (-(1 : ℝ) / 3)
  set a : ℝ := (2 : ℝ) ^ ((2 : ℝ) / 3)
  have halpha := alpha_bounds
  have halpha_pos : 0 < alpha := by dsimp only [alpha]; linarith only [halpha.1]
  have ha_half : a / 2 = 1 - alpha := by
    dsimp only [a, alpha]
    have h1 : (2 : ℝ) ^ ((2 : ℝ) / 3) / (2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ) / 3) := by
      conv_lhs => arg 2; rw [show (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) from (Real.rpow_one 2).symm]
      rw [← Real.rpow_sub (by norm_num)]; congr 1; norm_num
    linarith only [h1]
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have ha_le2 : a ≤ 2 := by
    calc a = (2 : ℝ) ^ ((2 : ℝ) / 3) := rfl
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  filter_upwards [Filter.eventually_ge_atTop (Real.exp (Real.exp (Real.exp (100 : ℝ))))] with x hx
  set u : ℝ := Real.log (Real.log x)
  set N := ⌊x⌋₊
  set V := ⌊Real.log x ^ 2⌋₊
  set Y : ℝ := Real.log x ^ (44 / 100 : ℝ)
  set z₀ : ℕ := ⌊x ^ (1 / (400 * u))⌋₊
  set K : ℕ := ⌊2 * u⌋₊
  set Msel : ℕ := ⌊10 * u⌋₊
  obtain ⟨hu_ge100, hu_big, hx_ge4, hlogx_ge1000, hlogu_le, hlogu_pos, hY_ge, hlogY,
    hz0_ge_exp20, hz0_ge2, hz0_le, hYZ, hlip, hN_exp20, hloglog_N, hloglog_z0_up,
    hloglog_z0_lo, hV_ge1, hharm_V⟩ := main_H2_params I hx
  have hu_pos : 0 < u := by linarith only [hu_big]
  have hx_pos : 0 < x := by linarith only [hx_ge4]
  have hlogx_pos : 0 < Real.log x := by linarith only [hlogx_ge1000]
  have hY_pos : 0 < Y := Real.rpow_pos_of_pos hlogx_pos _
  have hlogx_eq : Real.log x = Real.exp u := (Real.exp_log hlogx_pos).symm
  obtain ⟨d₀, hd_up, hd_lo_good, hd_lo_bad⟩ := I.all_d_char_prime_sum_bounds hY_ge hYZ hlip
  let targetSet : Set ℕ := {n : ℕ | 0 < n ∧ (n : ℝ) ≤ x ∧
    ∃ u₁ v₁ u₂ v₂ : ℕ, 0 < u₁ ∧ 0 < v₁ ∧ 0 < u₂ ∧ 0 < v₂ ∧
      v₁ ≤ V ∧ v₂ ≤ V ∧ ¬ IsSquare (v₁ * v₂) ∧ n = u₁ ^ 2 * v₁ ^ 3 + u₂ ^ 2 * v₂ ^ 3}
  let pairSet := (Finset.Icc 1 V ×ˢ Finset.Icc 1 V).filter (fun vp => ¬ IsSquare (vp.1 * vp.2))
  let pairBig := pairSet.filter (fun vp => Y < ((vp.1 * vp.2 : ℕ) : ℝ))
  let pairSmall := pairSet.filter (fun vp => ¬ Y < ((vp.1 * vp.2 : ℕ) : ℝ))
  let pairGood := pairSmall.filter (fun vp => I.sqfreePart (vp.1 * vp.2) ≠ d₀)
  let pairBad := pairSmall.filter (fun vp => I.sqfreePart (vp.1 * vp.2) = d₀)
  let setOfPair : ℕ × ℕ → Finset ℕ := fun vp =>
    (Finset.Icc 1 N).filter fun n =>
      ∃ u₁ u₂ : ℕ, 0 < u₁ ∧ 0 < u₂ ∧ n = u₁ ^ 2 * vp.1 ^ 3 + u₂ ^ 2 * vp.2 ^ 3
  have hncard_le : (targetSet.ncard : ℝ) ≤ ∑ vp ∈ pairSet, ((setOfPair vp).card : ℝ) := by
    have hsub : targetSet ⊆ ((pairSet.biUnion setOfPair : Finset ℕ) : Set ℕ) := by
      intro n ⟨hn_pos, hn_le, u₁, v₁, u₂, v₂, hu1, hv1, hu2, hv2, hv1V, hv2V, hns, hneq⟩
      rw [Finset.mem_coe, Finset.mem_biUnion]
      refine ⟨(v₁, v₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hv1, hv1V⟩, Finset.mem_Icc.mpr ⟨hv2, hv2V⟩⟩, hns⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn_pos, Nat.le_floor hn_le⟩, u₁, u₂, hu1, hu2, hneq⟩⟩
    have h1 : targetSet.ncard ≤ (pairSet.biUnion setOfPair).card := by
      calc targetSet.ncard ≤ ((pairSet.biUnion setOfPair : Finset ℕ) : Set ℕ).ncard :=
            Set.ncard_le_ncard hsub (Finset.finite_toSet _)
        _ = (pairSet.biUnion setOfPair).card := Set.ncard_coe_finset _
    exact_mod_cast h1.trans Finset.card_biUnion_le
  -- Bound 1: Large D > Y
  have hBig_bd : ∑ vp ∈ pairBig, ((setOfPair vp).card : ℝ) ≤
      x / Real.log x ^ alpha * u ^ 3 := by
    have heach : ∀ vp ∈ pairBig, ((setOfPair vp).card : ℝ) ≤
        (x / Real.sqrt Y) * ((1 : ℝ) / (vp.1 : ℝ)) * ((1 : ℝ) / (vp.2 : ℝ)) := by
      intro ⟨v₁, v₂⟩ hvp
      have hm := Finset.mem_filter.mp hvp
      have hps := Finset.mem_filter.mp hm.1
      have hv1 : 1 ≤ v₁ := (Finset.mem_Icc.mp (Finset.mem_product.mp hps.1).1).1
      have hv2 : 1 ≤ v₂ := (Finset.mem_Icc.mp (Finset.mem_product.mp hps.1).2).1
      have hgtY : Y < ((v₁ * v₂ : ℕ) : ℝ) := hm.2
      have htriv := fixed_pair_trivial_card_le hv1 hv2 hx_pos.le
      have hD_pos : (0 : ℝ) < ((v₁ * v₂ : ℕ) : ℝ) := by positivity
      have hpow : ((v₁ * v₂ : ℕ) : ℝ) ^ (3 / 2 : ℝ) = ((v₁ * v₂ : ℕ) : ℝ) * Real.sqrt ((v₁ * v₂ : ℕ) : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hD_pos.le (by norm_num)]; congr 1; norm_num
      have hsq_le : Real.sqrt Y ≤ Real.sqrt ((v₁ : ℝ) * (v₂ : ℝ)) := by
        rw [← Nat.cast_mul]; exact Real.sqrt_le_sqrt hgtY.le
      refine htriv.trans ?_
      rw [hpow, Nat.cast_mul]
      have hden_le : (v₁ : ℝ) * (v₂ : ℝ) * Real.sqrt Y ≤ (v₁ : ℝ) * (v₂ : ℝ) * Real.sqrt ((v₁ : ℝ) * (v₂ : ℝ)) :=
        mul_le_mul_of_nonneg_left hsq_le (by positivity)
      calc x / ((v₁ : ℝ) * (v₂ : ℝ) * Real.sqrt ((v₁ : ℝ) * (v₂ : ℝ)))
          ≤ x / ((v₁ : ℝ) * (v₂ : ℝ) * Real.sqrt Y) :=
            div_le_div_of_nonneg_left hx_pos.le (by positivity) hden_le
        _ = (x / Real.sqrt Y) * (1 / (v₁ : ℝ)) * (1 / (v₂ : ℝ)) := by ring
    have hY_vs_alpha : Real.log x ^ alpha ≤ Real.sqrt Y := by
      rw [Real.sqrt_eq_rpow]; dsimp only [Y]; rw [← Real.rpow_mul hlogx_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogx_ge1000]) (by dsimp only [alpha]; linarith only [halpha.2.1])
    calc ∑ vp ∈ pairBig, ((setOfPair vp).card : ℝ)
        ≤ ∑ vp ∈ pairBig, (x / Real.sqrt Y) * (1 / (vp.1 : ℝ)) * (1 / (vp.2 : ℝ)) := Finset.sum_le_sum heach
      _ ≤ ∑ vp ∈ Finset.Icc 1 V ×ˢ Finset.Icc 1 V, (x / Real.sqrt Y) * (1 / (vp.1 : ℝ)) * (1 / (vp.2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) fun _ _ _ => by positivity
      _ = (x / Real.sqrt Y) * (∑ v ∈ Finset.Icc 1 V, (1 : ℝ) / (v : ℝ)) ^ 2 := by
          rw [← sum_prod_inv_eq_sq V, Finset.mul_sum]; refine Finset.sum_congr rfl fun vp _ => by ring
      _ ≤ (x / Real.log x ^ alpha) * (3 * u) ^ 2 :=
          mul_le_mul (div_le_div_of_nonneg_left hx_pos.le (Real.rpow_pos_of_pos hlogx_pos _) hY_vs_alpha)
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hharm_V 2)
            (sq_nonneg _) (by positivity)
      _ ≤ x / Real.log x ^ alpha * u ^ 3 := by
          have : (3 * u) ^ 2 ≤ u ^ 3 := by nlinarith only [hu_big]
          exact mul_le_mul_of_nonneg_left this (by positivity)
  have hSplus_rel := fun vp (hvp : vp ∈ pairSmall) =>
    let hm := Finset.mem_filter.mp hvp
    let hps := Finset.mem_filter.mp hm.1
    main_H2_splus_rel I hx_ge4 hlogx_pos hu_big hY_ge hlogY hz0_ge_exp20 hz0_ge2 hz0_le
      hN_exp20 hloglog_N hloglog_z0_up hloglog_z0_lo hd_up hd_lo_good hd_lo_bad
      (Finset.mem_Icc.mp (Finset.mem_product.mp hps.1).1).1
      (Finset.mem_Icc.mp (Finset.mem_product.mp hps.1).2).1
      hps.2 (not_lt.mp hm.2)
  -- Bound 2: Small D Case 1 + Case 2 split for each vp ∈ pairSmall
  let case1Of : ℕ × ℕ → Finset ℕ := fun vp =>
    let D := vp.1 * vp.2
    let Lplus := (Finset.Icc 3 z₀).filter (fun p => p.Prime ∧ ¬ p ∣ D ∧ jacobiSym (-(D : ℤ)) p = 1)
    (Finset.Icc 1 N).filter fun n =>
      (∃ u₁ u₂ : ℕ, 0 < u₁ ∧ 0 < u₂ ∧ n = u₁ ^ 2 * vp.1 ^ 3 + u₂ ^ 2 * vp.2 ^ 3) ∧
      ((D : ℝ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ ((Lplus.filter (· ∣ n)).card))
  let case2Of : ℕ × ℕ → Finset ℕ := fun vp =>
    let D := vp.1 * vp.2
    let Lplus := (Finset.Icc 3 z₀).filter (fun p => p.Prime ∧ ¬ p ∣ D ∧ jacobiSym (-(D : ℤ)) p = 1)
    (Finset.Icc 1 N).filter fun n =>
      (∃ u₁ u₂ : ℕ, 0 < u₁ ∧ 0 < u₂ ∧ n = u₁ ^ 2 * vp.1 ^ 3 + u₂ ^ 2 * vp.2 ^ 3) ∧
      ((2 : ℝ) ^ ((Lplus.filter (· ∣ n)).card) < (D : ℝ) ^ (3 / 2 : ℝ))
  have hsmall_split : ∀ vp ∈ pairSmall,
      ((setOfPair vp).card : ℝ) ≤ ((case1Of vp).card : ℝ) + ((case2Of vp).card : ℝ) := by
    intro vp _
    have hsub : setOfPair vp ⊆ case1Of vp ∪ case2Of vp := fun n hn => by
      by_cases h : ((vp.1 * vp.2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≤
          (2 : ℝ) ^ ((((Finset.Icc 3 z₀).filter (fun p => p.Prime ∧ ¬ p ∣ vp.1 * vp.2 ∧ jacobiSym (-(vp.1 * vp.2 : ℤ)) p = 1)).filter (· ∣ n)).card)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2, lt_of_not_ge h⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hCase1_bd : ∑ vp ∈ pairSmall, ((case1Of vp).card : ℝ) ≤
      (2000 * Real.exp 265) * (x / Real.log x ^ alpha) * u ^ 6 := by
    have heach : ∀ vp ∈ pairSmall, ((case1Of vp).card : ℝ) ≤
        ((220 * Real.exp 265) * (x / Real.log x ^ alpha) * u ^ 4) * ((1 : ℝ) / (vp.1 : ℝ) * (1 / (vp.2 : ℝ))) := by
      intro ⟨v₁, v₂⟩ hvp
      have hps := Finset.mem_filter.mp (Finset.mem_filter.mp hvp).1
      have hv1 : 1 ≤ v₁ := (Finset.mem_Icc.mp (Finset.mem_product.mp hps.1).1).1
      have hv2 : 1 ≤ v₂ := (Finset.mem_Icc.mp (Finset.mem_product.mp hps.1).2).1
      obtain ⟨_, _, _, hSp_up, hcomp_bd, _, _⟩ := hSplus_rel (v₁, v₂) hvp
      have hc1 := small_D_case1_le hv1 hv2 hx_ge4 (z₀ := z₀)
      have hexp_arg : 2 + a * (∑ p ∈ (Finset.Icc 3 z₀).filter (fun p => p.Prime ∧ ¬ p ∣ v₁ * v₂ ∧ jacobiSym (-(v₁ * v₂ : ℤ)) p = 1),
            (1 : ℝ) / (p : ℝ)) +
          ∑ p ∈ ((Finset.Icc 1 N).filter Nat.Prime) \
            (((Finset.Icc 3 z₀).filter (fun p => p.Prime ∧ ¬ p ∣ v₁ * v₂ ∧ jacobiSym (-(v₁ * v₂ : ℤ)) p = 1)) ∪
              ((Finset.Icc 3 z₀).filter (fun p => p.Prime ∧ ¬ p ∣ v₁ * v₂ ∧ jacobiSym (-(v₁ * v₂ : ℤ)) p = -1))),
            (1 : ℝ) / (p : ℝ) ≤ (1 - alpha) * u + 4 * Real.log u + 265 := by
        have hmul : a * (∑ p ∈ (Finset.Icc 3 z₀).filter (fun p => p.Prime ∧ ¬ p ∣ v₁ * v₂ ∧ jacobiSym (-(v₁ * v₂ : ℤ)) p = 1),
            (1 : ℝ) / (p : ℝ)) ≤ a * ((1 / 2 : ℝ) * u + Real.log u + 70) :=
          mul_le_mul_of_nonneg_left hSp_up ha_pos.le
        have hcomp_bd' : ∑ p ∈ ((Finset.Icc 1 N).filter Nat.Prime) \
            (((Finset.Icc 3 z₀).filter (fun p => p.Prime ∧ ¬ p ∣ v₁ * v₂ ∧ jacobiSym (-(v₁ * v₂ : ℤ)) p = 1)) ∪
              ((Finset.Icc 3 z₀).filter (fun p => p.Prime ∧ ¬ p ∣ v₁ * v₂ ∧ jacobiSym (-(v₁ * v₂ : ℤ)) p = -1))),
            (1 : ℝ) / (p : ℝ) ≤ 2 * Real.log u + 120 := hcomp_bd
        have h1 : a * ((1 / 2 : ℝ) * u) = (1 - alpha) * u := by
          rw [show a * ((1 / 2 : ℝ) * u) = (a / 2) * u by ring, ha_half]
        have h2 : a * (Real.log u + 70) ≤ 2 * (Real.log u + 70) := by nlinarith only [ha_le2, hlogu_pos]
        have h3 : a * ((1 / 2 : ℝ) * u + Real.log u + 70) = a * ((1 / 2 : ℝ) * u) + a * (Real.log u + 70) := by ring
        linarith only [hmul, h1, h2, h3, hcomp_bd']
      have hexp_val : Real.exp ((1 - alpha) * u + 4 * Real.log u + 265) =
          Real.exp 265 * Real.log x / Real.log x ^ alpha * u ^ 4 := by
        rw [Real.exp_add, Real.exp_add]
        have h4log : Real.exp (4 * Real.log u) = u ^ 4 := by
          rw [show (4 : ℝ) * Real.log u = ((4 : ℕ) : ℝ) * Real.log u by norm_num, Real.exp_nat_mul, Real.exp_log hu_pos]
        have h1 : Real.exp ((1 - alpha) * u) = Real.log x / Real.log x ^ alpha := by
          rw [Real.rpow_def_of_pos hlogx_pos, show Real.log (Real.log x) = u from rfl,
              sub_mul, one_mul, Real.exp_sub, hlogx_eq, mul_comm alpha u]
        rw [h4log, h1]; ring
      have hle_exp : Real.exp _ ≤ Real.exp 265 * Real.log x / Real.log x ^ alpha * u ^ 4 :=
        (Real.exp_le_exp.mpr hexp_arg).trans_eq hexp_val
      have hcomb := hc1.trans (mul_le_mul_of_nonneg_left hle_exp (by positivity))
      refine hcomb.trans_eq ?_
      rw [Nat.cast_mul]
      field_simp [hlogx_pos.ne', (Real.rpow_pos_of_pos hlogx_pos alpha).ne',
        (by exact_mod_cast (by omega : 0 < v₁) : (0 : ℝ) < (v₁ : ℝ)).ne',
        (by exact_mod_cast (by omega : 0 < v₂) : (0 : ℝ) < (v₂ : ℝ)).ne']
    calc ∑ vp ∈ pairSmall, ((case1Of vp).card : ℝ)
        ≤ ∑ vp ∈ pairSmall, ((220 * Real.exp 265) * (x / Real.log x ^ alpha) * u ^ 4) *
            ((1 : ℝ) / (vp.1 : ℝ) * (1 / (vp.2 : ℝ))) := Finset.sum_le_sum heach
      _ ≤ ∑ vp ∈ Finset.Icc 1 V ×ˢ Finset.Icc 1 V, ((220 * Real.exp 265) * (x / Real.log x ^ alpha) * u ^ 4) *
            ((1 : ℝ) / (vp.1 : ℝ) * (1 / (vp.2 : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) fun _ _ _ => by positivity
      _ = ((220 * Real.exp 265) * (x / Real.log x ^ alpha) * u ^ 4) *
            (∑ v ∈ Finset.Icc 1 V, (1 : ℝ) / (v : ℝ)) ^ 2 := by rw [← Finset.mul_sum, sum_prod_inv_eq_sq V]
      _ ≤ ((220 * Real.exp 265) * (x / Real.log x ^ alpha) * u ^ 4) * (3 * u) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hharm_V 2) (by positivity)
      _ ≤ (2000 * Real.exp 265) * (x / Real.log x ^ alpha) * u ^ 6 := by
          have hnn : 0 ≤ Real.exp 265 * (x / Real.log x ^ alpha) * u ^ 6 := by positivity
          have heq : ((220 * Real.exp 265) * (x / Real.log x ^ alpha) * u ^ 4) * (3 * u) ^ 2 =
              1980 * (Real.exp 265 * (x / Real.log x ^ alpha) * u ^ 6) := by ring
          have heq2 : (2000 * Real.exp 265) * (x / Real.log x ^ alpha) * u ^ 6 =
              2000 * (Real.exp 265 * (x / Real.log x ^ alpha) * u ^ 6) := by ring
          linarith only [hnn, heq, heq2]
  -- Bound 3: Case 2 per-pair Selberg bound + split good vs bad + error
  have hlog2_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have he1 : Real.exp 1 < 4 := by linarith only [Real.exp_one_lt_d9]
      nlinarith only [hsq, he1, Real.exp_pos (1 / 2 : ℝ)]
    exact (Real.le_log_iff_exp_le (by norm_num)).mpr hexp
  have hcase2_pair : ∀ vp ∈ pairSmall,
      let D := vp.1 * vp.2
      let Lplus := (Finset.Icc 3 z₀).filter (fun p => p.Prime ∧ ¬ p ∣ D ∧ jacobiSym (-(D : ℤ)) p = 1)
      ((case2Of vp).card : ℝ) ≤
        (2 * Real.pi * Real.exp 1) * (x / (D : ℝ)) * Real.exp (-2 * alpha * ∑ p ∈ Lplus, (1 : ℝ) / (p : ℝ)) +
        50 * Y ^ (1 / 2 : ℝ) * (2 : ℝ) ^ K * ((z₀ : ℝ) ^ K) * ((z₀ : ℝ) ^ (4 * Msel)) * (Real.sqrt x + 1) := by
    intro ⟨v₁, v₂⟩ hvp
    have hm := Finset.mem_filter.mp hvp
    have hps := Finset.mem_filter.mp hm.1
    have hv1 : 1 ≤ v₁ := (Finset.mem_Icc.mp (Finset.mem_product.mp hps.1).1).1
    have hv2 : 1 ≤ v₂ := (Finset.mem_Icc.mp (Finset.mem_product.mp hps.1).2).1
    have hD_leY : ((v₁ * v₂ : ℕ) : ℝ) ≤ Y := not_lt.mp hm.2
    obtain ⟨_, _, _, hSp_up, _, _, _⟩ := hSplus_rel (v₁, v₂) hvp
    have hK_cond : ∀ k : ℕ, (2 : ℝ) ^ k < ((v₁ * v₂ : ℕ) : ℝ) ^ (3 / 2 : ℝ) → k ≤ K := by
      intro k hk
      have hlog : (k : ℝ) * Real.log 2 ≤ (3 / 2 : ℝ) * Real.log Y := by
        calc (k : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ k) := (Real.log_pow 2 k).symm
          _ ≤ Real.log (((v₁ * v₂ : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := Real.log_le_log (by positivity) hk.le
          _ = (3 / 2 : ℝ) * Real.log ((v₁ * v₂ : ℕ) : ℝ) := Real.log_rpow (by positivity) _
          _ ≤ (3 / 2 : ℝ) * Real.log Y := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hD_leY) (by norm_num)
      rw [hlogY] at hlog
      exact Nat.le_floor (by nlinarith only [hlog, hlog2_lo, Nat.cast_nonneg (α := ℝ) k, hu_pos])
    have hchern : ∑ p ∈ (Finset.Icc 3 z₀).filter (fun p => p.Prime ∧ ¬ p ∣ v₁ * v₂ ∧ jacobiSym (-(v₁ * v₂ : ℤ)) p = 1),
        (2 * (p : ℝ) - 1) / (((p : ℝ) - 1) ^ 2) ≤ ((Msel : ℝ) - 2) * Real.log 2 := by
      have hterm : ∀ p ∈ (Finset.Icc 3 z₀).filter (fun p => p.Prime ∧ ¬ p ∣ v₁ * v₂ ∧ jacobiSym (-(v₁ * v₂ : ℤ)) p = 1),
          (2 * (p : ℝ) - 1) / (((p : ℝ) - 1) ^ 2) ≤ 5 * ((1 : ℝ) / (p : ℝ)) := by
        intro p hp
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
        rw [mul_one_div, div_le_div_iff₀ (by nlinarith only [hp3]) (by linarith only [hp3])]
        nlinarith only [hp3]
      have hM_lo : 10 * u - 1 < (Msel : ℝ) := Nat.sub_one_lt_floor (10 * u)
      calc ∑ p ∈ (Finset.Icc 3 z₀).filter (fun p => p.Prime ∧ ¬ p ∣ v₁ * v₂ ∧ jacobiSym (-(v₁ * v₂ : ℤ)) p = 1),
              (2 * (p : ℝ) - 1) / (((p : ℝ) - 1) ^ 2)
          ≤ ∑ p ∈ (Finset.Icc 3 z₀).filter (fun p => p.Prime ∧ ¬ p ∣ v₁ * v₂ ∧ jacobiSym (-(v₁ * v₂ : ℤ)) p = 1),
              5 * ((1 : ℝ) / (p : ℝ)) := Finset.sum_le_sum hterm
        _ = 5 * ∑ p ∈ (Finset.Icc 3 z₀).filter (fun p => p.Prime ∧ ¬ p ∣ v₁ * v₂ ∧ jacobiSym (-(v₁ * v₂ : ℤ)) p = 1),
              (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ 5 * ((1 / 2 : ℝ) * u + Real.log u + 70) := mul_le_mul_of_nonneg_left hSp_up (by norm_num)
        _ ≤ ((Msel : ℝ) - 2) * Real.log 2 := by nlinarith only [hM_lo, hlog2_lo, hlogu_le, hu_big]
    have hc2 := small_D_case2_le I hv1 hv2 (le_trans (by norm_num : 1 ≤ 2) hz0_ge2) hx_ge4 hK_cond hchern
    refine hc2.trans ?_
    apply add_le_add le_rfl
    have hD12 : ((v₁ * v₂ : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ Y ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hD_leY (by norm_num)
    have hfac_nn : 0 ≤ 50 * ((2 : ℝ) ^ K * ((z₀ : ℝ) ^ K) * ((z₀ : ℝ) ^ (4 * Msel)) * (Real.sqrt x + 1)) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hD12 hfac_nn
    linarith only [hmul]
  have hCase2_err_bd := main_H2_case2_err (pairSmall := pairSmall) hx_ge4 hlogx_ge1000 hu_big hz0_ge2 hz0_le rfl rfl rfl
    ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  -- Main term of Case 2 on pairGood (sqfreePart D ≠ d₀)
  have hCase2_good_bd : ∑ vp ∈ pairGood,
      (2 * Real.pi * Real.exp 1) * (x / ((vp.1 * vp.2 : ℕ) : ℝ)) *
        Real.exp (-2 * alpha * ∑ p ∈ (Finset.Icc 3 z₀).filter (fun p => p.Prime ∧ ¬ p ∣ vp.1 * vp.2 ∧ jacobiSym (-(vp.1 * vp.2 : ℤ)) p = 1),
          (1 : ℝ) / (p : ℝ)) ≤
      (18 * Real.pi * Real.exp 61) * (x / Real.log x ^ alpha) * u ^ 4 := by
    have heach : ∀ vp ∈ pairGood,
        (2 * Real.pi * Real.exp 1) * (x / ((vp.1 * vp.2 : ℕ) : ℝ)) *
          Real.exp (-2 * alpha * ∑ p ∈ (Finset.Icc 3 z₀).filter (fun p => p.Prime ∧ ¬ p ∣ vp.1 * vp.2 ∧ jacobiSym (-(vp.1 * vp.2 : ℤ)) p = 1),
            (1 : ℝ) / (p : ℝ)) ≤
        ((2 * Real.pi * Real.exp 61) * (x / Real.log x ^ alpha) * u ^ 2) * ((1 : ℝ) / (vp.1 : ℝ) * (1 / (vp.2 : ℝ))) := by
      intro ⟨v₁, v₂⟩ hvp
      have hps := (Finset.mem_filter.mp hvp).1
      have hne := (Finset.mem_filter.mp hvp).2
      obtain ⟨_, _, _, _, _, hSp_lo, _⟩ := hSplus_rel (v₁, v₂) hps
      have hlo := hSp_lo hne
      have hexp_arg : -2 * alpha * ∑ p ∈ (Finset.Icc 3 z₀).filter (fun p => p.Prime ∧ ¬ p ∣ v₁ * v₂ ∧ jacobiSym (-(v₁ * v₂ : ℤ)) p = 1),
          (1 : ℝ) / (p : ℝ) ≤ -alpha * u + 2 * Real.log u + 60 := by
        have hlo' : (1 / 2 : ℝ) * u - 3 * Real.log u - 125 ≤
            ∑ p ∈ (Finset.Icc 3 z₀).filter (fun p => p.Prime ∧ ¬ p ∣ v₁ * v₂ ∧ jacobiSym (-(v₁ * v₂ : ℤ)) p = 1),
              (1 : ℝ) / (p : ℝ) := hlo
        have h1 : -2 * alpha * ∑ p ∈ (Finset.Icc 3 z₀).filter (fun p => p.Prime ∧ ¬ p ∣ v₁ * v₂ ∧ jacobiSym (-(v₁ * v₂ : ℤ)) p = 1),
            (1 : ℝ) / (p : ℝ) ≤ -2 * alpha * ((1 / 2 : ℝ) * u - 3 * Real.log u - 125) := by
          nlinarith only [hlo', halpha_pos]
        have halpha_lt : alpha < 21 / 100 := by dsimp only [alpha]; linarith only [halpha.2.1]
        nlinarith only [h1, halpha_lt, hlogu_pos]
      have hexp_val : Real.exp (-alpha * u + 2 * Real.log u + 60) = Real.exp 60 / Real.log x ^ alpha * u ^ 2 := by
        rw [Real.exp_add, Real.exp_add]
        have h2log : Real.exp (2 * Real.log u) = u ^ 2 := by
          rw [show (2 : ℝ) * Real.log u = ((2 : ℕ) : ℝ) * Real.log u by norm_num, Real.exp_nat_mul, Real.exp_log hu_pos]
        have ha_exp : Real.exp (-alpha * u) = (Real.log x ^ alpha)⁻¹ := by
          rw [Real.rpow_def_of_pos hlogx_pos, show Real.log (Real.log x) = u from rfl, ← Real.exp_neg]; congr 1; ring
        rw [h2log, ha_exp]; ring
      have hle_exp : Real.exp _ ≤ Real.exp 60 / Real.log x ^ alpha * u ^ 2 :=
        (Real.exp_le_exp.mpr hexp_arg).trans_eq hexp_val
      have h1 := mul_le_mul_of_nonneg_left hle_exp (show 0 ≤ (2 * Real.pi * Real.exp 1) * (x / ((v₁ * v₂ : ℕ) : ℝ)) by positivity)
      refine h1.trans_eq ?_
      rw [Nat.cast_mul, show Real.exp 61 = Real.exp 1 * Real.exp 60 by rw [← Real.exp_add]; norm_num]; ring
    calc ∑ vp ∈ pairGood, _ ≤ ∑ vp ∈ pairGood, ((2 * Real.pi * Real.exp 61) * (x / Real.log x ^ alpha) * u ^ 2) *
            ((1 : ℝ) / (vp.1 : ℝ) * (1 / (vp.2 : ℝ))) := Finset.sum_le_sum heach
      _ ≤ ∑ vp ∈ Finset.Icc 1 V ×ˢ Finset.Icc 1 V, ((2 * Real.pi * Real.exp 61) * (x / Real.log x ^ alpha) * u ^ 2) *
            ((1 : ℝ) / (vp.1 : ℝ) * (1 / (vp.2 : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)).trans (Finset.filter_subset _ _))
            fun _ _ _ => by positivity
      _ = ((2 * Real.pi * Real.exp 61) * (x / Real.log x ^ alpha) * u ^ 2) *
            (∑ v ∈ Finset.Icc 1 V, (1 : ℝ) / (v : ℝ)) ^ 2 := by rw [← Finset.mul_sum, sum_prod_inv_eq_sq V]
      _ ≤ ((2 * Real.pi * Real.exp 61) * (x / Real.log x ^ alpha) * u ^ 2) * (3 * u) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hharm_V 2) (by positivity)
      _ = (18 * Real.pi * Real.exp 61) * (x / Real.log x ^ alpha) * u ^ 4 := by ring
  -- Main term of Case 2 on pairBad (sqfreePart D = d₀)
  have hCase2_bad_bd : ∑ vp ∈ pairBad,
      (2 * Real.pi * Real.exp 1) * (x / ((vp.1 * vp.2 : ℕ) : ℝ)) *
        Real.exp (-2 * alpha * ∑ p ∈ (Finset.Icc 3 z₀).filter (fun p => p.Prime ∧ ¬ p ∣ vp.1 * vp.2 ∧ jacobiSym (-(vp.1 * vp.2 : ℤ)) p = 1),
          (1 : ℝ) / (p : ℝ)) ≤
      (72 * Real.pi * Real.exp 21) * (x / Real.log x ^ alpha) * u ^ 3 := by
    by_cases hemp : pairBad = ∅
    · rw [hemp, Finset.sum_empty]; positivity
    · obtain ⟨vp₀, hvp0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hps0 := (Finset.mem_filter.mp hvp0).1
      have heq0 : I.sqfreePart (vp₀.1 * vp₀.2) = d₀ := (Finset.mem_filter.mp hvp0).2
      obtain ⟨hd0_sf, hd0_ge2, hd0_leY, _, _, _, _⟩ := hSplus_rel vp₀ hps0
      rw [heq0] at hd0_sf hd0_ge2 hd0_leY
      have hd0_pos : (0 : ℝ) < (d₀ : ℝ) := by positivity
      have hd0_ge1 : 1 ≤ d₀ := by omega
      have h4d0_pow : (4 * (d₀ : ℝ)) ^ (1 / 3 : ℝ) ≤ 2 * (d₀ : ℝ) ^ (1 / 3 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hd0_pos.le]
        have h4_13 : (4 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
          have h1 : ((4 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 4 := by
            rw [← Real.rpow_natCast ((4 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]; norm_num
          by_contra hgt; push Not at hgt
          have h3 : (2 : ℝ) ^ 3 < ((4 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
          rw [h1] at h3; norm_num at h3
        exact mul_le_mul_of_nonneg_right h4_13 (Real.rpow_nonneg hd0_pos.le _)
      have heach : ∀ vp ∈ pairBad,
          (2 * Real.pi * Real.exp 1) * (x / ((vp.1 * vp.2 : ℕ) : ℝ)) *
            Real.exp (-2 * alpha * ∑ p ∈ (Finset.Icc 3 z₀).filter (fun p => p.Prime ∧ ¬ p ∣ vp.1 * vp.2 ∧ jacobiSym (-(vp.1 * vp.2 : ℤ)) p = 1),
              (1 : ℝ) / (p : ℝ)) ≤
          ((4 * Real.pi * Real.exp 21) * (x / Real.log x ^ alpha) * u * (d₀ : ℝ) ^ (1 / 3 : ℝ)) *
            ((1 : ℝ) / ((vp.1 * vp.2 : ℕ) : ℝ)) := by
        intro ⟨v₁, v₂⟩ hvp
        have hps := (Finset.mem_filter.mp hvp).1
        have heq := (Finset.mem_filter.mp hvp).2
        obtain ⟨_, _, _, _, _, _, hSp_bad⟩ := hSplus_rel (v₁, v₂) hps
        have hlo := hSp_bad heq
        have hlog4d_nn : 0 ≤ Real.log (4 * (d₀ : ℝ)) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 4 * d₀))
        have hexp_arg : -2 * alpha * ∑ p ∈ (Finset.Icc 3 z₀).filter (fun p => p.Prime ∧ ¬ p ∣ v₁ * v₂ ∧ jacobiSym (-(v₁ * v₂ : ℤ)) p = 1),
            (1 : ℝ) / (p : ℝ) ≤ -alpha * u + (1 / 3 : ℝ) * Real.log (4 * (d₀ : ℝ)) + Real.log u + 20 := by
          have hlo' : (1 / 2 : ℝ) * u - (3 / 4 : ℝ) * Real.log (4 * (d₀ : ℝ)) - 2 * Real.log u - 30 ≤
              ∑ p ∈ (Finset.Icc 3 z₀).filter (fun p => p.Prime ∧ ¬ p ∣ v₁ * v₂ ∧ jacobiSym (-(v₁ * v₂ : ℤ)) p = 1),
                (1 : ℝ) / (p : ℝ) := hlo
          have h1 : -2 * alpha * ∑ p ∈ (Finset.Icc 3 z₀).filter (fun p => p.Prime ∧ ¬ p ∣ v₁ * v₂ ∧ jacobiSym (-(v₁ * v₂ : ℤ)) p = 1),
              (1 : ℝ) / (p : ℝ) ≤ -2 * alpha * ((1 / 2 : ℝ) * u - (3 / 4 : ℝ) * Real.log (4 * (d₀ : ℝ)) - 2 * Real.log u - 30) := by
            nlinarith only [hlo', halpha_pos]
          have halpha_lt : alpha < 21 / 100 := by dsimp only [alpha]; linarith only [halpha.2.1]
          have halpha_32 : (3 / 2 : ℝ) * alpha < 1 / 3 := by dsimp only [alpha]; linarith only [halpha.2.2]
          nlinarith only [h1, halpha_lt, halpha_32, hlogu_pos, hlog4d_nn]
        have hexp_val : Real.exp (-alpha * u + (1 / 3 : ℝ) * Real.log (4 * (d₀ : ℝ)) + Real.log u + 20) =
            Real.exp 20 * u * (4 * (d₀ : ℝ)) ^ (1 / 3 : ℝ) / Real.log x ^ alpha := by
          rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hu_pos]
          have h1 : Real.exp ((1 / 3 : ℝ) * Real.log (4 * (d₀ : ℝ))) = (4 * (d₀ : ℝ)) ^ (1 / 3 : ℝ) := by
            rw [Real.rpow_def_of_pos (by positivity)]; congr 1; ring
          have ha_exp : Real.exp (-alpha * u) = (Real.log x ^ alpha)⁻¹ := by
            rw [Real.rpow_def_of_pos hlogx_pos, show Real.log (Real.log x) = u from rfl, ← Real.exp_neg]; congr 1; ring
          rw [h1, ha_exp]; ring
        have hle_exp : Real.exp _ ≤ Real.exp 20 * u * (2 * (d₀ : ℝ) ^ (1 / 3 : ℝ)) / Real.log x ^ alpha :=
          ((Real.exp_le_exp.mpr hexp_arg).trans_eq hexp_val).trans
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h4d0_pow (by positivity)) (Real.rpow_nonneg hlogx_pos.le _))
        have h1 := mul_le_mul_of_nonneg_left hle_exp (show 0 ≤ (2 * Real.pi * Real.exp 1) * (x / ((v₁ * v₂ : ℕ) : ℝ)) by positivity)
        refine h1.trans_eq ?_
        rw [show Real.exp 21 = Real.exp 1 * Real.exp 20 by rw [← Real.exp_add]; norm_num]; ring
      have hbad_sub : pairBad ⊆ (Finset.Icc 1 V ×ˢ Finset.Icc 1 V).filter (fun vp => d₀ ∣ vp.1 * vp.2) := by
        intro ⟨v₁, v₂⟩ hvp
        have hps := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hvp).1).1
        have heq := (Finset.mem_filter.mp hvp).2
        have hv1 : 1 ≤ v₁ := (Finset.mem_Icc.mp (Finset.mem_product.mp hps.1).1).1
        have hv2 : 1 ≤ v₂ := (Finset.mem_Icc.mp (Finset.mem_product.mp hps.1).2).1
        exact Finset.mem_filter.mpr ⟨hps.1, heq ▸ I.sqfreePart_dvd (Nat.mul_pos hv1 hv2)⟩
      have hd0_cancel : (d₀ : ℝ) ^ (1 / 3 : ℝ) * ((d₀.divisors.card : ℝ) / (d₀ : ℝ)) ≤ 2 := by
        have hdiv := divisor_card_le_two_sqrt hd0_ge1
        have hpow : (d₀ : ℝ) ^ (1 / 3 : ℝ) * (Real.sqrt (d₀ : ℝ) / (d₀ : ℝ)) ≤ 1 := by
          rw [Real.sqrt_eq_rpow, mul_div_assoc', div_le_one hd0_pos, ← Real.rpow_add hd0_pos]
          calc (d₀ : ℝ) ^ ((1 / 3 : ℝ) + (1 / 2 : ℝ)) ≤ (d₀ : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd0_ge1) (by norm_num)
            _ = (d₀ : ℝ) := Real.rpow_one _
        have h1 : (d₀ : ℝ) ^ (1 / 3 : ℝ) * ((d₀.divisors.card : ℝ) / (d₀ : ℝ)) ≤
            (d₀ : ℝ) ^ (1 / 3 : ℝ) * (2 * Real.sqrt (d₀ : ℝ) / (d₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdiv hd0_pos.le) (Real.rpow_nonneg hd0_pos.le _)
        linarith only [h1, hpow, show (d₀ : ℝ) ^ (1 / 3 : ℝ) * (2 * Real.sqrt (d₀ : ℝ) / (d₀ : ℝ)) =
            2 * ((d₀ : ℝ) ^ (1 / 3 : ℝ) * (Real.sqrt (d₀ : ℝ) / (d₀ : ℝ))) by ring]
      calc ∑ vp ∈ pairBad, _
          ≤ ∑ vp ∈ pairBad, ((4 * Real.pi * Real.exp 21) * (x / Real.log x ^ alpha) * u * (d₀ : ℝ) ^ (1 / 3 : ℝ)) *
              ((1 : ℝ) / ((vp.1 * vp.2 : ℕ) : ℝ)) := Finset.sum_le_sum heach
        _ = ((4 * Real.pi * Real.exp 21) * (x / Real.log x ^ alpha) * u * (d₀ : ℝ) ^ (1 / 3 : ℝ)) *
              ∑ vp ∈ pairBad, (1 : ℝ) / ((vp.1 * vp.2 : ℕ) : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ ((4 * Real.pi * Real.exp 21) * (x / Real.log x ^ alpha) * u * (d₀ : ℝ) ^ (1 / 3 : ℝ)) *
              ∑ vp ∈ (Finset.Icc 1 V ×ˢ Finset.Icc 1 V).filter (fun vp => d₀ ∣ vp.1 * vp.2),
                (1 : ℝ) / ((vp.1 * vp.2 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hbad_sub fun _ _ _ => by positivity) (by positivity)
        _ ≤ ((4 * Real.pi * Real.exp 21) * (x / Real.log x ^ alpha) * u * (d₀ : ℝ) ^ (1 / 3 : ℝ)) *
              ((d₀.divisors.card : ℝ) / (d₀ : ℝ) * (∑ w ∈ Finset.Icc 1 V, (1 : ℝ) / (w : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left (sum_inv_dvd_le hd0_ge1 hV_ge1) (by positivity)
        _ = ((4 * Real.pi * Real.exp 21) * (x / Real.log x ^ alpha) * u) *
              ((d₀ : ℝ) ^ (1 / 3 : ℝ) * ((d₀.divisors.card : ℝ) / (d₀ : ℝ))) *
              (∑ w ∈ Finset.Icc 1 V, (1 : ℝ) / (w : ℝ)) ^ 2 := by ring
        _ ≤ ((4 * Real.pi * Real.exp 21) * (x / Real.log x ^ alpha) * u) * 2 * (3 * u) ^ 2 := by
            have h1 := mul_le_mul_of_nonneg_left hd0_cancel (show 0 ≤ (4 * Real.pi * Real.exp 21) * (x / Real.log x ^ alpha) * u by positivity)
            exact mul_le_mul h1 (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hharm_V 2)
              (sq_nonneg _) (by positivity)
        _ = (72 * Real.pi * Real.exp 21) * (x / Real.log x ^ alpha) * u ^ 3 := by ring
  -- Combine Case 2 total
  have hCase2_bd : ∑ vp ∈ pairSmall, ((case2Of vp).card : ℝ) ≤
      ((18 * Real.pi * Real.exp 61) * u ^ 4 + (72 * Real.pi * Real.exp 21) * u ^ 3 + 1) *
        (x / Real.log x ^ alpha) := by
    have hsplit_gb : pairSmall = pairGood ∪ pairBad := by
      ext vp; simp only [Finset.mem_union, pairGood, pairBad, Finset.mem_filter]; tauto
    have hdisj_gb : Disjoint pairGood pairBad := by
      rw [Finset.disjoint_left]; intro vp h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    calc ∑ vp ∈ pairSmall, ((case2Of vp).card : ℝ)
        ≤ ∑ vp ∈ pairSmall,
            ((2 * Real.pi * Real.exp 1) * (x / ((vp.1 * vp.2 : ℕ) : ℝ)) *
              Real.exp (-2 * alpha * ∑ p ∈ (Finset.Icc 3 z₀).filter (fun p => p.Prime ∧ ¬ p ∣ vp.1 * vp.2 ∧ jacobiSym (-(vp.1 * vp.2 : ℤ)) p = 1),
                (1 : ℝ) / (p : ℝ)) +
              50 * Y ^ (1 / 2 : ℝ) * (2 : ℝ) ^ K * ((z₀ : ℝ) ^ K) * ((z₀ : ℝ) ^ (4 * Msel)) * (Real.sqrt x + 1)) :=
          Finset.sum_le_sum hcase2_pair
      _ = (∑ vp ∈ pairGood, (2 * Real.pi * Real.exp 1) * (x / ((vp.1 * vp.2 : ℕ) : ℝ)) *
            Real.exp (-2 * alpha * ∑ p ∈ (Finset.Icc 3 z₀).filter (fun p => p.Prime ∧ ¬ p ∣ vp.1 * vp.2 ∧ jacobiSym (-(vp.1 * vp.2 : ℤ)) p = 1),
              (1 : ℝ) / (p : ℝ))) +
          (∑ vp ∈ pairBad, (2 * Real.pi * Real.exp 1) * (x / ((vp.1 * vp.2 : ℕ) : ℝ)) *
            Real.exp (-2 * alpha * ∑ p ∈ (Finset.Icc 3 z₀).filter (fun p => p.Prime ∧ ¬ p ∣ vp.1 * vp.2 ∧ jacobiSym (-(vp.1 * vp.2 : ℤ)) p = 1),
              (1 : ℝ) / (p : ℝ))) +
          (pairSmall.card : ℝ) *
            (50 * Y ^ (1 / 2 : ℝ) * (2 : ℝ) ^ K * ((z₀ : ℝ) ^ K) * ((z₀ : ℝ) ^ (4 * Msel)) * (Real.sqrt x + 1)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hsplit_gb, Finset.sum_union hdisj_gb]
      _ ≤ (18 * Real.pi * Real.exp 61) * (x / Real.log x ^ alpha) * u ^ 4 +
          (72 * Real.pi * Real.exp 21) * (x / Real.log x ^ alpha) * u ^ 3 +
          x / Real.log x ^ alpha := add_le_add (add_le_add hCase2_good_bd hCase2_bad_bd) hCase2_err_bd
      _ = ((18 * Real.pi * Real.exp 61) * u ^ 4 + (72 * Real.pi * Real.exp 21) * u ^ 3 + 1) *
            (x / Real.log x ^ alpha) := by ring
  -- Final assembly: absorb all constants into u ^ 10
  have hsplit_bs : pairSet = pairBig ∪ pairSmall := by
    ext vp; simp only [Finset.mem_union, pairBig, pairSmall, Finset.mem_filter]; tauto
  have hdisj_bs : Disjoint pairBig pairSmall := by
    rw [Finset.disjoint_left]; intro vp h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have htotal : (targetSet.ncard : ℝ) ≤
      (u ^ 3 + (2000 * Real.exp 265) * u ^ 6 +
        (18 * Real.pi * Real.exp 61) * u ^ 4 + (72 * Real.pi * Real.exp 21) * u ^ 3 + 1) *
        (x / Real.log x ^ alpha) := by
    have hsum_small : ∑ vp ∈ pairSmall, ((setOfPair vp).card : ℝ) ≤
        ∑ vp ∈ pairSmall, ((case1Of vp).card : ℝ) + ∑ vp ∈ pairSmall, ((case2Of vp).card : ℝ) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hsmall_split
    calc (targetSet.ncard : ℝ)
        ≤ ∑ vp ∈ pairSet, ((setOfPair vp).card : ℝ) := hncard_le
      _ = (∑ vp ∈ pairBig, ((setOfPair vp).card : ℝ)) + ∑ vp ∈ pairSmall, ((setOfPair vp).card : ℝ) := by
          rw [hsplit_bs, Finset.sum_union hdisj_bs]
      _ ≤ (x / Real.log x ^ alpha * u ^ 3) +
            ((2000 * Real.exp 265) * (x / Real.log x ^ alpha) * u ^ 6 +
              ((18 * Real.pi * Real.exp 61) * u ^ 4 + (72 * Real.pi * Real.exp 21) * u ^ 3 + 1) *
                (x / Real.log x ^ alpha)) :=
          add_le_add hBig_bd (hsum_small.trans (add_le_add hCase1_bd hCase2_bd))
      _ = (u ^ 3 + (2000 * Real.exp 265) * u ^ 6 +
            (18 * Real.pi * Real.exp 61) * u ^ 4 + (72 * Real.pi * Real.exp 21) * u ^ 3 + 1) *
            (x / Real.log x ^ alpha) := by ring
  have hconst_le : u ^ 3 + (2000 * Real.exp 265) * u ^ 6 +
      (18 * Real.pi * Real.exp 61) * u ^ 4 + (72 * Real.pi * Real.exp 21) * u ^ 3 + 1 ≤ u ^ (10 : ℝ) := by
    have hu3_ge : Real.exp 300 ≤ u ^ 3 := by
      calc Real.exp 300 = Real.exp (100 : ℝ) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ u ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le hu_ge100 3
    have h2000 : (2000 : ℝ) * Real.exp 265 ≤ Real.exp 300 := by
      have h1 : (2000 : ℝ) ≤ Real.exp 35 := by
        have hdom := exp_dom_pow4 (t := 35) (by norm_num); norm_num at hdom; linarith only [hdom]
      calc (2000 : ℝ) * Real.exp 265 ≤ Real.exp 35 * Real.exp 265 :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp 300 := by rw [← Real.exp_add]; norm_num
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hexp61 : 18 * Real.pi * Real.exp 61 ≤ Real.exp 300 := by
      have h1 : 18 * Real.pi ≤ 100 := by linarith only [hpi4]
      have h2 : (100 : ℝ) ≤ Real.exp 239 := by linarith only [Real.add_one_le_exp (239 : ℝ)]
      calc 18 * Real.pi * Real.exp 61 ≤ Real.exp 239 * Real.exp 61 :=
            mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
        _ = Real.exp 300 := by rw [← Real.exp_add]; norm_num
    have hexp21 : 72 * Real.pi * Real.exp 21 ≤ Real.exp 300 := by
      have h1 : 72 * Real.pi ≤ 300 := by linarith only [hpi4]
      have h2 : (300 : ℝ) ≤ Real.exp 279 := by
        have hdom := exp_dom_pow4 (t := 279) (by norm_num); norm_num at hdom; linarith only [hdom]
      calc 72 * Real.pi * Real.exp 21 ≤ Real.exp 279 * Real.exp 21 :=
            mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
        _ = Real.exp 300 := by rw [← Real.exp_add]; norm_num
    have hu10 : u ^ (10 : ℝ) = u ^ (10 : ℕ) := Real.rpow_natCast u 10
    rw [hu10]
    have hu1 : (1 : ℝ) ≤ u := by linarith only [hu_big]
    have hu3_u9 : u ^ 3 ≤ u ^ 9 := pow_le_pow_right₀ hu1 (by omega)
    have hu4_u6 : u ^ 4 ≤ u ^ 6 := pow_le_pow_right₀ hu1 (by omega)
    have hu3_u6 : u ^ 3 ≤ u ^ 6 := pow_le_pow_right₀ hu1 (by omega)
    have h1_u9 : (1 : ℝ) ≤ u ^ 9 := one_le_pow₀ hu1
    have hterm1 : (2000 * Real.exp 265) * u ^ 6 ≤ u ^ 9 := by
      have h1 := mul_le_mul_of_nonneg_right (h2000.trans hu3_ge) (pow_nonneg hu_pos.le 6)
      linarith only [h1, show u ^ 3 * u ^ 6 = u ^ 9 by ring]
    have hterm2 : (18 * Real.pi * Real.exp 61) * u ^ 4 ≤ u ^ 9 := by
      have h1 := mul_le_mul (hexp61.trans hu3_ge) hu4_u6 (pow_nonneg hu_pos.le 4) (pow_nonneg hu_pos.le 3)
      linarith only [h1, show u ^ 3 * u ^ 6 = u ^ 9 by ring]
    have hterm3 : (72 * Real.pi * Real.exp 21) * u ^ 3 ≤ u ^ 9 := by
      have h1 := mul_le_mul (hexp21.trans hu3_ge) hu3_u6 (pow_nonneg hu_pos.le 3) (pow_nonneg hu_pos.le 3)
      linarith only [h1, show u ^ 3 * u ^ 6 = u ^ 9 by ring]
    have h5u9 : 5 * u ^ 9 ≤ u ^ 10 := by
      rw [show u ^ 10 = u * u ^ 9 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith only [hu_big]) (pow_nonneg hu_pos.le 9)
    linarith only [hu3_u9, h1_u9, hterm1, hterm2, hterm3, h5u9]
  have hfin := htotal.trans (mul_le_mul_of_nonneg_right hconst_le (by positivity))
  dsimp only [targetSet, V, u, alpha] at hfin
  exact hfin.trans_eq (mul_comm _ _)


end Helpers

theorem main : H1 → H2 → OMA.R_Erdos1081_erdos_1081_variants_blomer_granville_R1_H2_R1.H2 := by
  rintro ⟨hmert_up, sqfreePart, chiNegDInt, hsq_pos, hsq_sf, hsq_dvd, hsq_ge2, hJ_sq,
    hchi_val, hchi_eq, hall_d⟩ ⟨hmert_lo, hselberg⟩
  let I : PartDInputs := {
    sqfreePart := sqfreePart,
    sqfreePart_pos := hsq_pos,
    sqfreePart_squarefree := hsq_sf,
    sqfreePart_dvd := fun hn => hsq_dvd _ hn,
    two_le_sqfreePart_of_not_isSquare := fun hn hns => hsq_ge2 _ hn hns,
    jacobiSym_neg_eq_sqfreePart := fun hD hp hpD => hJ_sq _ _ hD hp hpD,
    chiNegDInt := chiNegDInt,
    chiNegDInt_values := hchi_val,
    chiNegDInt_eq_jacobiSym_neg := fun hd hp => hchi_eq _ _ hd hp,
    mertens_upper_exact := fun hX => hmert_up _ hX,
    all_d_char_prime_sum_bounds := fun {Y} hY {Z} hYZ hlip => hall_d Y hY Z hYZ hlip,
    mertens_lower_Icc := hmert_lo,
    harmonic_le_one_add_log := harmonic_le_one_add_log,
    inv_sq_sum_le_one := inv_sq_sum_le_one,
    squarefree_prod_primes := squarefree_prod_primes,
    primeFactors_prod_primes := primeFactors_prod_primes,
    selberg_quad_upper_chernoff_gen := fun {c₁ c₂ m₀} hc1 hc2 hm0 hm0_sf hm0_c1 hm0_J {L z₀ M D T} hL hz0 hD hzMD hT hSD =>
      hselberg c₁ c₂ m₀ hc1 hc2 hm0 hm0_sf hm0_c1 hm0_J L z₀ M D T hL hz0 hD hzMD hT hSD
  }
  have hα : Erdos1081.alpha = 1 - (2 : ℝ) ^ (-(1 : ℝ) / 3) := by
    unfold Erdos1081.alpha
    congr 2
  simpa only [OMA.R_Erdos1081_erdos_1081_variants_blomer_granville_R1_H2_R1.H2, hα] using main_H2 I

end OMA.R_Erdos1081_erdos_1081_variants_blomer_granville_R1_H2_R1_H2_R2
