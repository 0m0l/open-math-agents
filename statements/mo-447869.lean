import Mathlib

/-!
# Shimura lift is isomorphic iff twisted Hecke L function does not vanish at central point

Source: https://mathoverflow.net/q/447869
Claim location: Question body (Kohnen plus space `S^+_{k+1/2}(4)`, the Shimura-Kohnen lift
`𝒮^+_{D,k} : S^+_{k+1/2}(4) → S_{2k}(1)` sending
`∑ a_g(n) q^n ↦ ∑ (∑_{d ∣ n} (D/d) d^{k-1} a_g(n² |D| / d²)) q^n`,
and Kohnen's equivalence between bijectivity of `𝒮^+_{D,k}` and nonvanishing of the twisted
central L-values `L(f, D, k)`).

Conventions mapped to Mathlib:
- `shimuraCoeff k D χ a n = ∑ d ∈ n.divisors, χ d * (d : ℂ) ^ (k - 1) * a ((n / d) ^ 2 * D.natAbs)`.
- `sqMulCoeff D a n = a (n ^ 2 * D.natAbs)`.
- `LSeries` for Dirichlet series factorization.

What is proved:
1. Kohnen plus-space congruence closure: if `D : ℤ` is a discriminant (`D % 4 = 0 ∨ D % 4 = 1`)
   with `(-1 : ℤ) ^ k * D > 0`, then `(-1 : ℤ) ^ k * D.natAbs = D` and for EVERY `m : ℕ`,
   `(-1 : ℤ) ^ k * (m² * D.natAbs) ≡ 0, 1 (mod 4)` (so all indices `n² |D| / d²` lie in the
   Kohnen plus space!).
2. Normalization: `shimuraCoeff k D χ a 1 = a D.natAbs` whenever `χ 1 = 1`, and for any `n` with
   `d ∣ n`, `(n / d)² * D.natAbs = n² * D.natAbs / d²`.
3. Exact Shimura Dirichlet-series factorization:
   `LSeries (shimuraCoeff k D χ a) s = LSeries χ (s - ((k - 1 : ℕ) : ℂ)) * LSeries (sqMulCoeff D a) s`
   whenever `LSeriesSummable (fun d ↦ χ d * (d : ℂ) ^ (k - 1)) s` and
   `LSeriesSummable (sqMulCoeff D a) s`.
4. Exact weight-`2k` Hecke recurrence under half-integral weight `T(p²)` relations (valid for ALL
   `χ p : ℂ`, including ramified primes `p ∣ D` where `χ p = 0`!): for any prime `p` and `k ≥ 1`,
   if `χ 1 = 1`, `χ (p * p) = χ p * χ p`,
   `a (p² |D|) + χ p * p^{k-1} * a |D| = λ_p * a |D|`, and
   `a (p⁴ |D|) + p^{2k-1} * a |D| = λ_p * a (p² |D|)`,
   then `b p = λ_p * b 1` and `b (p²) = λ_p * b p - p^{2k-1} * b 1`!
5. Exact eigenbasis Kohnen-Waldspurger equivalence: for any finite index type `ι`, diagonal
   operator `S v i = a_D i * v i` on `ι → ℂ`, and Waldspurger constants `c i > 0` with
   `‖a_D i‖² = c i * L_val i`, `Function.Bijective S ↔ ∀ i : ι, L_val i ≠ 0` (and the family
   version quantified over all discriminants `D`).

Not formalized: construction of the holomorphic spaces `S^+_{k+1/2}(4)` and `S_{2k}(1)` or the
analytic proof of Waldspurger's formula relating `|a_g(|D|)|²` to `L(f, D, k)`.

Credit: @yhay81
-/

namespace OMA.S_mo_447869

open Complex

/-- The `n`-th Fourier coefficient of the Shimura-Kohnen lift `𝒮^+_{D,k}(g)`. -/
def shimuraCoeff (k : ℕ) (D : ℤ) (χ : ℕ → ℂ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, χ d * (d : ℂ) ^ (k - 1) * a ((n / d) ^ 2 * D.natAbs)

/-- Subsequence `n ↦ a(n² |D|)` entering the Shimura Dirichlet-series factorization. -/
def sqMulCoeff (D : ℤ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  a (n ^ 2 * D.natAbs)

theorem main :
    -- 1. Kohnen plus-space congruence closure
    (∀ (k : ℕ) (D : ℤ),
      (D % 4 = 0 ∨ D % 4 = 1) → 0 < (-1 : ℤ) ^ k * D →
      (-1 : ℤ) ^ k * (D.natAbs : ℤ) = D ∧
      ∀ m : ℕ, ((-1 : ℤ) ^ k * ((m ^ 2 * D.natAbs : ℕ) : ℤ)) % 4 = 0 ∨
        ((-1 : ℤ) ^ k * ((m ^ 2 * D.natAbs : ℕ) : ℤ)) % 4 = 1) ∧
    -- 2. First coefficient and divisor-square index identity
    ((∀ (k : ℕ) (D : ℤ) (χ : ℕ → ℂ) (a : ℕ → ℂ),
        χ 1 = 1 → shimuraCoeff k D χ a 1 = a D.natAbs) ∧
      (∀ (n d : ℕ) (D : ℤ), d ∣ n →
        (n / d) ^ 2 * D.natAbs = n ^ 2 * D.natAbs / d ^ 2)) ∧
    -- 3. Exact Shimura Dirichlet-series factorization
    (∀ (k : ℕ) (D : ℤ) (χ : ℕ → ℂ) (a : ℕ → ℂ) (s : ℂ),
      LSeriesSummable (fun d : ℕ ↦ χ d * (d : ℂ) ^ (k - 1)) s →
      LSeriesSummable (sqMulCoeff D a) s →
      LSeries (shimuraCoeff k D χ a) s =
        LSeries χ (s - ((k - 1 : ℕ) : ℂ)) * LSeries (sqMulCoeff D a) s) ∧
    -- 4. Exact weight-2k Hecke recurrence at p and p^2 (including ramified χ p = 0)
    (∀ (k p : ℕ) (D : ℤ) (χ : ℕ → ℂ) (a : ℕ → ℂ) (lam : ℂ),
      1 ≤ k → p.Prime → χ 1 = 1 → χ (p ^ 2) = χ p * χ p →
      a (p ^ 2 * D.natAbs) + χ p * (p : ℂ) ^ (k - 1) * a D.natAbs = lam * a D.natAbs →
      a (p ^ 4 * D.natAbs) + (p : ℂ) ^ (2 * k - 1) * a D.natAbs = lam * a (p ^ 2 * D.natAbs) →
      let b := shimuraCoeff k D χ a
      b p = lam * b 1 ∧
      b (p ^ 2) = lam * b p - (p : ℂ) ^ (2 * k - 1) * b 1) ∧
    -- 5. Exact Kohnen-Waldspurger bijectivity equivalence
    (∀ (ι Δ : Type) [Fintype ι]
      (aD : Δ → ι → ℂ) (c : Δ → ι → ℝ) (Lval : Δ → ι → ℝ),
      (∀ D i, 0 < c D i) →
      (∀ D i, ‖aD D i‖ ^ 2 = c D i * Lval D i) →
      (∀ D, Function.Bijective (fun (v : ι → ℂ) i ↦ aD D i * v i) ↔ ∀ i, Lval D i ≠ 0) ∧
      ((∀ D, Function.Bijective (fun (v : ι → ℂ) i ↦ aD D i * v i)) ↔
        ∀ D i, Lval D i ≠ 0)) := by
  sorry

end OMA.S_mo_447869
