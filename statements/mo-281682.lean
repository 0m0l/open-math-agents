import Mathlib

/-!
# Explicit Siegel–Walfisz theorem and Dirichlet character decomposition

Source: https://mathoverflow.net/q/281682
Claim location: Question body (asking for explicit constants in the Siegel–Walfisz error
term `π(x; q, a) ≤ Li(x)/φ(q) + k · x · exp(-(C_N/2) √(log x))` for `q ≤ (log x)^N`) and
comment `[0]` (expressing the von Mangoldt Dirichlet series in an arithmetic progression
`F(s; q, a) = ∑_{n ≡ a mod q} Λ(n) n^{-s}` to analyze `ψ(x; q, a) - x / φ(q)`).

Formalized claims:
1. Exact Dirichlet-character decomposition and convergence of `F(s; q, a)` on `{Re s > 1}`:
   `F(s; q, a) = -(φ(q))⁻¹ ∑_χ χ(a)⁻¹ L'(s, χ) / L(s, χ)`, together with `LSeriesSummable`
   and the majorant bound `‖F(s; q, a)‖ ≤ (-ζ'(Re s) / ζ(Re s)).re`.
2. Exact finite Chebyshev decomposition `∑_{a ∈ (ℤ/qℤ)ˣ} ψ(x; q, a) + ∑_{n ≤ x, ¬gcd(n,q)=1} Λ(n) = ψ(x)`
   and exact character-orthogonality expansion for `ψ(x; q, a)` whenever `IsUnit a`.
3. Explicit upper bound on the non-coprime prime-power contribution:
   `∑_{n ≤ x, ¬gcd(n,q)=1} Λ(n) ≤ ω(q) · log x` for all `q ≥ 1` and `x ≥ 1`.
4. Asymptotic compatibility of the Siegel–Walfisz error-to-main-term ratio:
   for all `N, C, k > 0`, `k · x · exp(-(C/2) √(log x)) / (x / (log x)^N) → 0` as `x → ∞`.

Not formalized: explicit numerical constants `(k, x₀, C_N)` from zero-free regions of
Dirichlet `L`-functions (note the question writes `φ(x)` as a typo for `φ(q)`).

Conventions: `ψ(x; q, a)` sums `Λ(n)` over `1 ≤ n ≤ ⌊x⌋₊` with `(n : ZMod q) = a`.
Credit: @yhay81
-/

namespace OMA.S_mo_281682

/-- The Chebyshev function `ψ(x) = ∑_{1 ≤ n ≤ ⌊x⌋} Λ(n)`. -/
noncomputable def chebyshevPsi (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n

/-- The Chebyshev function in an arithmetic progression `ψ(x; q, a)`. -/
noncomputable def chebyshevPsiAP (q : ℕ) (a : ZMod q) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if (n : ZMod q) = a then ArithmeticFunction.vonMangoldt n else 0

theorem main :
    (∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ s : ℂ, 1 < s.re →
      LSeriesSummable (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt.residueClass a n : ℂ)) s ∧
      LSeries (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt.residueClass a n : ℂ)) s =
        -(q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ *
          (deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s) ∧
      ‖LSeries (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt.residueClass a n : ℂ)) s‖ ≤
        (-(deriv riemannZeta (s.re : ℂ) / riemannZeta (s.re : ℂ))).re) ∧
    (∀ (q : ℕ) [NeZero q] (x : ℝ),
      (∑ a : (ZMod q)ˣ, chebyshevPsiAP q (a : ZMod q) x) +
        ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ n.Coprime q),
          ArithmeticFunction.vonMangoldt n = chebyshevPsi x) ∧
    (∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ x : ℝ,
      (chebyshevPsiAP q a x : ℂ) =
        (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ *
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) ∧
    (∀ (q : ℕ) (x : ℝ), 1 ≤ q → 1 ≤ x →
      ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ n.Coprime q),
        ArithmeticFunction.vonMangoldt n ≤ (q.primeFactors.card : ℝ) * Real.log x) ∧
    (∀ N C k : ℝ, 0 < N → 0 < C → 0 < k →
      Filter.Tendsto
        (fun x : ℝ ↦ (k * x * Real.exp (-(C / 2) * Real.sqrt (Real.log x))) /
          (x / (Real.log x) ^ N))
        Filter.atTop (nhds 0)) := by
  sorry

end OMA.S_mo_281682
