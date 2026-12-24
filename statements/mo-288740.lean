import Mathlib

/-!
# Root number formula for holomorphic newforms and Maass forms

Source: https://mathoverflow.net/q/288740
Claim location: Question body (`ε_f = i^k μ(N) √N λ_f(N)` for a holomorphic cusp newform
`f ∈ S_k(N)^new` of squarefree level `N`) and Peter Humphries's comment `[4]`
(item `(1)`: the formula holds only for squarefree level, since `λ_f(p) = 0` when `p^2 ∣ N`
and nebentypus is principal; item `(2)`: the same formula without `i^k` holds for even or odd
weight-zero Maass forms of principal nebentypus).

Formalized claims:
1. Algebraic relation between the holomorphic root-number expression
   `rootNum k N λ = i^k μ(N) √N λ` and the Maass expression `maassRootNum N λ = μ(N) √N λ`:
   `rootNum k N λ = i^k * maassRootNum N λ`, `rootNum (2m) N λ = (-1)^m * maassRootNum N λ`,
   and `rootNum (4m) N λ = maassRootNum N λ`.
2. For squarefree `N ≥ 1` and multiplicative eigenvalues `λ` satisfying `√p · λ(p) ∈ {1, -1}`
   for every prime `p ∣ N` (Atkin–Lehner eigenvalues at squarefree level):
   - Euler product factorization `rootNum k N (λ N) = i^k ∏_{p ∣ N} (-√p · λ p)`,
   - unimodularity `‖rootNum k N (λ N)‖ = 1` and `maassRootNum N (λ N) ∈ {1, -1}`
     (hence `rootNum (2m) N (λ N) ∈ {1, -1}`),
   - multiplicativity `maassRootNum (M * N) (λ (M * N)) = maassRootNum M (λ M) * maassRootNum N (λ N)`
     for coprime squarefree `M, N`.
   - Atkin–Lehner sign relation: if `λ N = η / √N` with `η ∈ {1, -1}`, then
     `maassRootNum N (λ N) = μ(N) * η` and `rootNum k N (λ N) = i^k * μ(N) * η`.
3. Non-squarefree failure (Peter Humphries `[4](1)`): whenever `p^2 ∣ N` (for `p` prime, or
   any `¬ Squarefree N`), both `rootNum k N λ = 0` and `maassRootNum N λ = 0` for every `λ`
   (hence neither lies in `{1, -1}`), and if moreover `λ` is multiplicative with `λ p = 0`,
   the prime-factor product `∏_{q ∣ N} (-√q · λ q)` also vanishes.
4. Concrete witnesses at `N = 1`, `N = 2`, `N = 6`, and `N = 4`.

Not formalized: the analytic Atkin–Lehner involution on `S_k(Γ₀(N))` and Proposition 8.1 of
Duke–Friedlander–Iwaniec for Maass forms.
Credit: @yhay81
-/

namespace OMA.S_mo_288740

/-- Holomorphic newform root-number expression `i^k μ(N) √N λ`. -/
noncomputable def rootNum (k N : ℕ) (lam : ℂ) : ℂ :=
  Complex.I ^ k * (ArithmeticFunction.moebius N : ℂ) * (Real.sqrt N : ℂ) * lam

/-- Weight-zero Maass form root-number expression `μ(N) √N λ` (without the `i^k` factor). -/
noncomputable def maassRootNum (N : ℕ) (lam : ℂ) : ℂ :=
  (ArithmeticFunction.moebius N : ℂ) * (Real.sqrt N : ℂ) * lam

theorem main :
    (∀ k N : ℕ, ∀ lam : ℂ, rootNum k N lam = Complex.I ^ k * maassRootNum N lam) ∧
    (∀ m N : ℕ, ∀ lam : ℂ, rootNum (2 * m) N lam = (-1 : ℂ) ^ m * maassRootNum N lam) ∧
    (∀ m N : ℕ, ∀ lam : ℂ, rootNum (4 * m) N lam = maassRootNum N lam) ∧
    (∀ (N : ℕ) (k : ℕ) (lam : ArithmeticFunction ℂ),
      Squarefree N → lam.IsMultiplicative →
      (∀ p ∈ N.primeFactors, (Real.sqrt p : ℂ) * lam p = 1 ∨ (Real.sqrt p : ℂ) * lam p = -1) →
      rootNum k N (lam N) =
        Complex.I ^ k * ∏ p ∈ N.primeFactors, (-(Real.sqrt p : ℂ) * lam p) ∧
      ‖rootNum k N (lam N)‖ = 1 ∧
      (maassRootNum N (lam N) = 1 ∨ maassRootNum N (lam N) = -1) ∧
      (Even k → rootNum k N (lam N) = 1 ∨ rootNum k N (lam N) = -1)) ∧
    (∀ (M N : ℕ) (lam : ArithmeticFunction ℂ),
      M.Coprime N → lam.IsMultiplicative →
      maassRootNum (M * N) (lam (M * N)) = maassRootNum M (lam M) * maassRootNum N (lam N)) ∧
    (∀ (k N : ℕ) (eta lam : ℂ), 1 ≤ N →
      (eta = 1 ∨ eta = -1) → lam = eta / (Real.sqrt N : ℂ) →
      maassRootNum N lam = (ArithmeticFunction.moebius N : ℂ) * eta ∧
      rootNum k N lam = Complex.I ^ k * (ArithmeticFunction.moebius N : ℂ) * eta) ∧
    (∀ (k N : ℕ) (lam : ℂ), ¬ Squarefree N →
      rootNum k N lam = 0 ∧ maassRootNum N lam = 0 ∧
      rootNum k N lam ≠ 1 ∧ rootNum k N lam ≠ -1) ∧
    (∀ (p N : ℕ) (lam : ℕ → ℂ), p.Prime → 1 ≤ N → p ^ 2 ∣ N → lam p = 0 →
      ¬ Squarefree N ∧
      maassRootNum N (lam N) = 0 ∧
      ∏ q ∈ N.primeFactors, (-(Real.sqrt q : ℂ) * lam q) = 0) ∧
    (∀ k : ℕ, rootNum k 1 1 = Complex.I ^ k ∧ maassRootNum 1 1 = 1) ∧
    (rootNum 2 2 (1 / (Real.sqrt 2 : ℂ)) = 1 ∧
      maassRootNum 2 (1 / (Real.sqrt 2 : ℂ)) = -1 ∧
      maassRootNum 6 (1 / (Real.sqrt 6 : ℂ)) = 1 ∧
      ∀ k : ℕ, ∀ lam : ℂ, rootNum k 4 lam = 0) := by
  sorry

end OMA.S_mo_288740
