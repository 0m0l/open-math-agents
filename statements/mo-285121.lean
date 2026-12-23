import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Generalized hypergeometric function `₄F₃(a, a, a, a; a + 1, a + 1, 2a; 1)`

MathOverflow 285121 asks for a closed formula for the generalized hypergeometric series at `z = 1`:
`₄F₃(a, a, a, a; a + 1, a + 1, 2a; 1)`
in terms of the Gamma function and its logarithmic derivatives `ψ = Γ' / Γ`, analogous to the
identity
`₃F₂(a, a, a; a + 1, 2a; 1) = (Γ(2a + 1) / (4 Γ(a)^2)) * (ψ'(a / 2) - ψ'((a + 1) / 2))`.

We establish:
1. For every real `a > 0`, both `₄F₃(a, a, a, a; a + 1, a + 1, 2a; 1)` and
   `₃F₂(a, a, a; a + 1, 2a; 1)` converge absolutely, and the `n`-th term of `₄F₃` admits the
   exact Gamma representation
   `(a^2 * Γ(2a) / Γ(a)^2) * (Γ(a + n)^2 / ((a + n)^2 * Γ(2a + n) * n!))`.
2. For every positive integer `m ≥ 1`, an exact closed formula for
   `₄F₃(m, m, m, m; m + 1, m + 1, 2m; 1)` in terms of `Γ`, the trigamma function `ψ'`,
   the tetragamma function `ψ''`, harmonic numbers, and an explicit finite rational sum
   arising from partial fractions, together with its explicit `ℚ`-linear decomposition in
   `{1, π^2, ζ(3)}`.
3. Explicit closed evaluations for `m = 1, 2, 3`, and verification of the benchmark `₃F₂`
   trigamma identity at `m = 1, 2`.
-/

namespace OMA.S_mo_285121

/-- The rising factorial (Pochhammer symbol) `(a)_n = ∏_{k < n} (a + k)`. -/
def poch (a : ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range n, (a + (k : ℝ))

/-- The `n`-th term of `₄F₃(a, a, a, a; a + 1, a + 1, 2a; 1)`. -/
noncomputable def hyper4F3Term (a : ℝ) (n : ℕ) : ℝ :=
  (poch a n) ^ 4 / ((poch (a + 1) n) ^ 2 * poch (2 * a) n * (n.factorial : ℝ))

/-- The generalized hypergeometric series `₄F₃(a, a, a, a; a + 1, a + 1, 2a; 1)`. -/
noncomputable def hyper4F3Val (a : ℝ) : ℝ :=
  ∑' n : ℕ, hyper4F3Term a n

/-- The `n`-th term of `₃F₂(a, a, a; a + 1, 2a; 1)`. -/
noncomputable def hyper3F2Term (a : ℝ) (n : ℕ) : ℝ :=
  (poch a n) ^ 3 / (poch (a + 1) n * poch (2 * a) n * (n.factorial : ℝ))

/-- The generalized hypergeometric series `₃F₂(a, a, a; a + 1, 2a; 1)`. -/
noncomputable def hyper3F2Val (a : ℝ) : ℝ :=
  ∑' n : ℕ, hyper3F2Term a n

/-- The trigamma function `ψ'(x) = ∑_{n=0}^∞ 1 / (x + n)^2` for `x > 0`. -/
noncomputable def trigamma (x : ℝ) : ℝ :=
  ∑' n : ℕ, (1 : ℝ) / (x + (n : ℝ)) ^ 2

/-- The tetragamma function `ψ''(x) = -2 ∑_{n=0}^∞ 1 / (x + n)^3` for `x > 0`. -/
noncomputable def tetragamma (x : ℝ) : ℝ :=
  -2 * ∑' n : ℕ, (1 : ℝ) / (x + (n : ℝ)) ^ 3

/-- The `(m - 1)`-th harmonic number `H_{m-1} = ∑_{j=1}^{m-1} 1 / j`. -/
noncomputable def harmonicSum (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico 1 m, (1 : ℝ) / (j : ℝ)

/-- The simple-pole partial-fraction residue
`B_k(m) = (-1)^{m-k-1} * C(m+k-1, k) * C(m-1, k) / k^2` at `x = -(m + k)`. -/
noncomputable def pfResidue (m k : ℕ) : ℝ :=
  (-1 : ℝ) ^ (m - k - 1) * ((m + k - 1).choose k : ℝ) * ((m - 1).choose k : ℝ) / (k : ℝ) ^ 2

/-- The finite rational telescoping sum `- ∑_{k=1}^{m-1} B_k(m) ∑_{j=0}^{k-1} 1 / (m + j)`. -/
noncomputable def ratTelescope (m : ℕ) : ℝ :=
  - ∑ k ∈ Finset.Ico 1 m, pfResidue m k * ∑ j ∈ Finset.range k, (1 : ℝ) / ((m + j : ℕ) : ℝ)

/-- Apéry's constant `ζ(3) = ∑_{n=0}^∞ 1 / (n + 1)^3`. -/
noncomputable def zeta3 : ℝ :=
  ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 3

/-- Main theorem resolving MathOverflow 285121:
1. For all real `a > 0`, `₄F₃(a, a, a, a; a + 1, a + 1, 2a; 1)` and
   `₃F₂(a, a, a; a + 1, 2a; 1)` converge, with the exact Gamma termwise identity for `₄F₃`.
2. For every positive integer `m ≥ 1`, `₄F₃(m, m, m, m; m + 1, m + 1, 2m; 1)` admits an exact
   closed formula in terms of `Γ`, `ψ'`, `ψ''`, harmonic numbers, and rational partial-fraction
   residues, yielding an explicit `ℚ`-linear combination of `ζ(3)`, `π^2`, and `1`.
3. Explicit closed values at `m = 1, 2, 3`, together with the benchmark `₃F₂` trigamma
   evaluations at `m = 1, 2`. -/
theorem main :
    (∀ a : ℝ, 0 < a →
      Summable (hyper4F3Term a) ∧
      Summable (hyper3F2Term a) ∧
      ∀ n : ℕ, hyper4F3Term a n =
        (a ^ 2 * Real.Gamma (2 * a) / (Real.Gamma a) ^ 2) *
          ((Real.Gamma (a + (n : ℝ))) ^ 2 /
            ((a + (n : ℝ)) ^ 2 * Real.Gamma (2 * a + (n : ℝ)) * (n.factorial : ℝ)))) ∧
    (∀ m : ℕ, 1 ≤ m →
      hyper4F3Val (m : ℝ) =
        ((m : ℝ) * Real.Gamma (2 * (m : ℝ) + 1) / (2 * (Real.Gamma (m : ℝ)) ^ 2)) *
          ((-1 : ℝ) ^ (m - 1) * (-(1 / 2 : ℝ) * tetragamma (m : ℝ)) +
            (-1 : ℝ) ^ m * (2 * harmonicSum m) * trigamma (m : ℝ) +
            ratTelescope m) ∧
      hyper4F3Val (m : ℝ) =
        ((m : ℝ) * Real.Gamma (2 * (m : ℝ) + 1) / (2 * (Real.Gamma (m : ℝ)) ^ 2)) *
          ((-1 : ℝ) ^ (m - 1) * zeta3 +
            (-1 : ℝ) ^ m * (harmonicSum m / 3) * Real.pi ^ 2 +
            ((-1 : ℝ) ^ m * ∑ j ∈ Finset.Ico 1 m, (1 : ℝ) / (j : ℝ) ^ 3 +
              (-1 : ℝ) ^ (m + 1) * (2 * harmonicSum m) *
                ∑ j ∈ Finset.Ico 1 m, (1 : ℝ) / (j : ℝ) ^ 2 +
              ratTelescope m))) ∧
    (hyper4F3Val 1 = zeta3 ∧
      hyper4F3Val 2 = -24 * zeta3 + 8 * Real.pi ^ 2 - 48 ∧
      hyper4F3Val 3 = 270 * zeta3 - 135 * Real.pi ^ 2 + 2025 / 2) ∧
    (hyper3F2Val 1 =
        Real.Gamma 3 / (4 * (Real.Gamma 1) ^ 2) * (trigamma (1 / 2) - trigamma 1) ∧
      hyper3F2Val 2 =
        Real.Gamma 5 / (4 * (Real.Gamma 2) ^ 2) * (trigamma 1 - trigamma (3 / 2))) := by
  sorry

end OMA.S_mo_285121
