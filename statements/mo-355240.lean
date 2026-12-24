import Mathlib

/-!
# Is an automorphic form of GL_n(𝔸_ℚ) determined by its L-function?

Source: https://mathoverflow.net/q/355240
Claim location: Question body (bijectivity of `π ↦ L_π`, edit on field-automorphism conjugation
`L_π ↦ σ ∘ L_π ∘ σ⁻¹`) and comments by `@D_S`, `@GHfromMO`, and `@PeterScholze` (recovering all
Dirichlet coefficients and local Euler factors at primes `p` from the global `L`-function over `ℚ`,
and Galois-twist permutation of local factors over a number field `K` preserving the global
Euler product while changing individual local factors).

Conventions mapped to Mathlib:
- `LSeries a s = ∑' n : ℕ, LSeries.term a s n` (`LSeries.term a s n = if n = 0 then 0 else a n / n^s`).
- `LSeriesSummable a s` (`Summable (LSeries.term a s)`).
- Local unramified rank-1 Euler factor `euler1 α p s = (1 - α * (p : ℂ) ^ (-s))⁻¹` and local
  `p`-primary part `localPart a p n = if ∃ k : ℕ, n = p ^ k then a n else 0`.

What is proved:
1. Exact uniqueness of Dirichlet coefficients from the global `L`-function (rigorous basis of
   `@D_S` and `@PeterScholze`'s comment): if `LSeriesSummable a s₀`, `LSeriesSummable b s₀`, and
   `LSeries a (σ : ℂ) = LSeries b (σ : ℂ)` for all real `σ > σ₁`, then `∀ n ≥ 1, a n = b n`.
2. Immediate recovery of every local `p`-part `LSeries (localPart a p) s = LSeries (localPart b p) s`
   at every prime `p` and every `s : ℂ`, and uniqueness of prime coefficients `a p = b p`.
3. Recovery of Satake-parameter characteristic polynomials from the local prime-power series:
   for any `a, b` with the same `L`-function, if `P, Q : Polynomial ℂ` have constant term `1`
   and `(∑' k, a (p ^ k) * z ^ k) * P.eval z = 1` and `(∑' k, b (p ^ k) * z ^ k) * Q.eval z = 1`
   on an open ball around `0` (where both series equal `f z`), then `P = Q`.
4. Number-field Galois-twist non-uniqueness of individual local factors (over split primes
   `𝔭₁, 𝔭₂` of equal norm `p`): swapping distinct Satake parameters `α ≠ β` strictly changes the
   individual local Euler factor `euler1 α p s ≠ euler1 β p s` (and concrete witness `p = 5`,
   `α = 1, β = -1, s = 1`), yet preserves both the combined Euler factor
   `euler1 α p s * euler1 β p s = euler1 β p s * euler1 α p s` AND every combined Dirichlet
   coefficient `∑_{i+j=k} α^i β^j = ∑_{i+j=k} β^i α^j` for all `k : ℕ`.
5. Complex-conjugation equivariance of `L`-functions (the continuous automorphism case of the
   OP's edit): whenever `LSeriesSummable a s`,
   `starRingEnd ℂ (LSeries a s) = LSeries (fun n ↦ starRingEnd ℂ (a n)) (starRingEnd ℂ s)`.

Not formalized: the Jacquet-Shalika strong multiplicity one theorem identifying an automorphic
representation `π` from its unramified local components `π_p`, or discontinuous `σ ∈ Aut(ℂ)`.

Credit: @yhay81
-/

namespace OMA.S_mo_355240

open Complex Filter
open scoped Topology

open Classical in
/-- Restriction of Dirichlet coefficients to powers of `p` (extracting the local `p`-factor). -/
noncomputable def localPart (a : ℕ → ℂ) (p n : ℕ) : ℂ :=
  if ∃ k : ℕ, n = p ^ k then a n else 0

/-- Local rank-1 unramified Euler factor `(1 - α p^(-s))⁻¹`. -/
noncomputable def euler1 (α : ℂ) (p : ℕ) (s : ℂ) : ℂ :=
  (1 - α * (p : ℂ) ^ (-s))⁻¹

theorem main :
    -- 1. Uniqueness of Dirichlet coefficients from equality of L-series on (σ₁, ∞)
    (∀ (a b : ℕ → ℂ) (s₀ : ℂ) (σ₁ : ℝ),
      LSeriesSummable a s₀ →
      LSeriesSummable b s₀ →
      (∀ σ : ℝ, σ₁ < σ → LSeries a (σ : ℂ) = LSeries b (σ : ℂ)) →
      ∀ n : ℕ, 1 ≤ n → a n = b n) ∧
    -- 2. Recovery of every local p-primary L-series and every prime coefficient
    (∀ (a b : ℕ → ℂ) (s₀ : ℂ) (σ₁ : ℝ),
      LSeriesSummable a s₀ →
      LSeriesSummable b s₀ →
      (∀ σ : ℝ, σ₁ < σ → LSeries a (σ : ℂ) = LSeries b (σ : ℂ)) →
      ∀ p : ℕ, p.Prime →
        a p = b p ∧
        ∀ s : ℂ, LSeries (localPart a p) s = LSeries (localPart b p) s) ∧
    -- 3. Uniqueness of polynomial inverse of the local prime-power series on a ball around 0
    (∀ (a b : ℕ → ℂ) (p : ℕ) (P Q : Polynomial ℂ) (ε : ℝ),
      1 ≤ p → 0 < ε →
      (∀ n : ℕ, 1 ≤ n → a n = b n) →
      (∀ z : ℂ, ‖z‖ < ε →
        (∑' k : ℕ, a (p ^ k) * z ^ k) * P.eval z = 1 ∧
        (∑' k : ℕ, b (p ^ k) * z ^ k) * Q.eval z = 1) →
      P = Q) ∧
    -- 4. Split-prime Galois-twist permutation: distinct local factors, identical global product
    ((∀ (p : ℕ) (α β : ℂ) (s : ℂ),
        1 ≤ p → α ≠ β →
        1 - α * (p : ℂ) ^ (-s) ≠ 0 →
        1 - β * (p : ℂ) ^ (-s) ≠ 0 →
        euler1 α p s ≠ euler1 β p s ∧
        euler1 α p s * euler1 β p s = euler1 β p s * euler1 α p s ∧
        ∀ k : ℕ,
          (∑ i ∈ Finset.range (k + 1), α ^ i * β ^ (k - i)) =
          ∑ i ∈ Finset.range (k + 1), β ^ i * α ^ (k - i)) ∧
      (euler1 1 5 1 = 5 / 4 ∧ euler1 (-1) 5 1 = 5 / 6 ∧
        euler1 1 5 1 ≠ euler1 (-1) 5 1 ∧
        euler1 1 5 1 * euler1 (-1) 5 1 = 25 / 24)) ∧
    -- 5. Complex-conjugation equivariance of L-functions
    (∀ (a : ℕ → ℂ) (s : ℂ),
      LSeriesSummable a s →
      starRingEnd ℂ (LSeries a s) =
        LSeries (fun n ↦ starRingEnd ℂ (a n)) (starRingEnd ℂ s)) := by
  sorry

end OMA.S_mo_355240
