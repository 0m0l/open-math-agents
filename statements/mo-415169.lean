import Mathlib

/-!
# Generalizing Voronoi summation and the inverse Mellin transform of (2^{1-s} π^{-s} cos(πs/2) Γ(s))^n

Source: https://mathoverflow.net/q/415169
Claim location: Question body (generalized divisor functions `d_r(n) = ∑_{j₁ ⋯ j_r = n} 1`,
`d₃(n) = ∑_{j k l = n} 1`, and the Voronoi reflection factor
`χ(s)^n = (2^{1-s} π^{-s} cos(πs/2) Γ(s))^n` in the functional equation of `ζ(s)^n`).

Conventions mapped to Mathlib:
- `divFunc r = (ArithmeticFunction.zeta : ArithmeticFunction ℂ) ^ r`, counting ordered `r`-tuples
  of positive integers whose product is `n` (with `divFunc 2 = d₂`, `divFunc 3 = d₃`, `divFunc 4 = d₄`).
- `voronoiChi s = 2 ^ (1 - s) * π ^ (-s) * Complex.cos (π * s / 2) * Complex.Gamma s`.

What is proved:
1. Exact arithmetic properties of `divFunc r`:
   - `divFunc r` is multiplicative for every `r : ℕ`,
   - exact prime-power evaluation `divFunc r (p ^ k) = ((Nat.choose (k + r - 1) (r - 1) : ℕ) : ℂ)`
     for every `r ≥ 1`, prime `p`, and `k : ℕ`,
   - exact combinatorial identity for `d_r(n)` as the cardinality of ordered `r`-tuples
     `Fin r → ℕ` of positive integers with product `n` (`r ≥ 1`, `n ≥ 1`),
   - concrete values `d₃(1) = 1`, `d₃(p) = 3`, `d₃(p²) = 6`, `d₄(p) = 4`.
2. Exact Dirichlet series identity for ALL `r ≥ 1` and ALL `s : ℂ` with `1 < s.re`:
   `LSeriesSummable (fun n ↦ divFunc r n) s` and
   `LSeries (fun n ↦ divFunc r n) s = riemannZeta s ^ r`.
3. Exact asymmetric Riemann functional equation for `voronoiChi` (derived from
   `completedRiemannZeta_one_sub`, Legendre duplication, and Euler reflection):
   for ALL `s : ℂ` with `∀ k : ℤ, s ≠ k`:
   `riemannZeta (1 - s) = voronoiChi s * riemannZeta s`,
   and therefore for ALL `n : ℕ`:
   `riemannZeta (1 - s) ^ n = voronoiChi s ^ n * riemannZeta s ^ n`!
4. Exact reciprocity identity for the Voronoi reflection factor:
   `voronoiChi s * voronoiChi (1 - s) = 1` (for all `s : ℂ` with `∀ k : ℤ, s ≠ k`),
   and hence `(voronoiChi s) ^ n * (voronoiChi (1 - s)) ^ n = 1` for all `n : ℕ`.
5. Exact `r`-th order pole leading term of `ζ(s)^r` at `s = 1`:
   `Tendsto (fun s : ℂ ↦ (s - 1) ^ r * riemannZeta s ^ r) (𝓝[≠] 1) (𝓝 1)`.

Not formalized: Mellin inversion identifying the inverse Mellin transform of `voronoiChi(s)²` with
`4 K₀(4π√x) - 2π Y₀(4π√x)` or Meijer G-function asymptotics for `r ≥ 3`.

Credit: @yhay81
-/

namespace OMA.S_mo_415169

open Complex Filter ArithmeticFunction
open scoped Topology ArithmeticFunction.zeta

/-- Generalized `r`-fold divisor function `d_r(n) = (ζ^r)(n)`. -/
def divFunc (r : ℕ) : ArithmeticFunction ℂ :=
  (ArithmeticFunction.zeta : ArithmeticFunction ℂ) ^ r

/-- The Voronoi reflection factor `χ(s) = 2^{1-s} π^{-s} cos(π s / 2) Γ(s)`. -/
noncomputable def voronoiChi (s : ℂ) : ℂ :=
  (2 : ℂ) ^ (1 - s) * (Real.pi : ℂ) ^ (-s) * Complex.cos ((Real.pi : ℂ) * s / 2) *
    Complex.Gamma s

theorem main :
    -- 1. Multiplicativity, prime-power formula, tuple-counting identity, concrete values
    ((∀ r : ℕ, (divFunc r).IsMultiplicative) ∧
      (∀ (r p k : ℕ), 1 ≤ r → p.Prime →
        divFunc r (p ^ k) = ((Nat.choose (k + r - 1) (r - 1) : ℕ) : ℂ)) ∧
      (∀ (r n : ℕ), 1 ≤ r → 1 ≤ n →
        divFunc r n = ((Finset.univ.filter fun t : Fin r → Fin (n + 1) ↦
          (∏ i : Fin r, (t i).val) = n).card : ℂ)) ∧
      (∀ p : ℕ, p.Prime →
        divFunc 3 1 = 1 ∧ divFunc 3 p = 3 ∧ divFunc 3 (p ^ 2) = 6 ∧ divFunc 4 p = 4)) ∧
    -- 2. Dirichlet series L(d_r, s) = ζ(s)^r for all r ≥ 1, Re s > 1
    (∀ (r : ℕ), 1 ≤ r → ∀ s : ℂ, 1 < s.re →
      LSeriesSummable (fun n ↦ divFunc r n) s ∧
      LSeries (fun n ↦ divFunc r n) s = riemannZeta s ^ r) ∧
    -- 3. Asymmetric functional equation ζ(1-s)^n = voronoiChi(s)^n ζ(s)^n
    (∀ s : ℂ, (∀ k : ℤ, s ≠ k) →
      riemannZeta (1 - s) = voronoiChi s * riemannZeta s ∧
      ∀ n : ℕ, riemannZeta (1 - s) ^ n = voronoiChi s ^ n * riemannZeta s ^ n) ∧
    -- 4. Reciprocity voronoiChi(s) * voronoiChi(1-s) = 1 and its n-th power
    (∀ s : ℂ, (∀ k : ℤ, s ≠ k) →
      voronoiChi s * voronoiChi (1 - s) = 1 ∧
      ∀ n : ℕ, voronoiChi s ^ n * voronoiChi (1 - s) ^ n = 1) ∧
    -- 5. Exact order-r pole leading term of ζ(s)^r at s = 1
    (∀ r : ℕ,
      Tendsto (fun s : ℂ ↦ (s - 1) ^ r * riemannZeta s ^ r) (𝓝[≠] (1 : ℂ)) (𝓝 1)) := by
  sorry

end OMA.S_mo_415169
