import Mathlib

/-!
# Shimura correspondence for half-integral weight forms and Hecke eigenforms

Source: https://mathoverflow.net/q/310817
Claim location: Question body (the Shimura correspondence `Sh_t : S_{k+1/2}(Γ₀(4N), χ) → S_{2k}(Γ₀(4N), χ²)`
for squarefree `t ≥ 1`, asking about the image character and whether Hecke eigenforms /
newforms lift to Hecke eigenforms / newforms).
Note: the question writes `S_{2k}(Γ₀(4N), χ²)` in its display equation and `S_{2k}(Γ₀(4N), χ)`
in its final sentence; the true target nebentypus is `χ²` (so `χ² = χ` holds iff `χ = 1`,
not merely when `χ` is real).

Formalized claims:
1. Shimura's exact `t`-th lift coefficient sequence
   `b_t(n) = ∑_{d ∣ n} ψ(d) · d^{k-1} · a(t · (n / d)²)` (where in the classical lift
   `ψ(d) = χ(d) · ((-1)^k t / d)` is completely multiplicative):
   - exact Dirichlet convolution `(shimuraFactor k ψ * sqSubseq t a) n = b_t(n)` for `n ≥ 1`,
   - `b_t(1) = a(t)` when `ψ 1 = 1`,
   - exact Dirichlet-series factorization `L(b_t, s) = L(ψ, s - (k - 1)) · L(a(t · n²), s)`
     on their domain of absolute convergence.
2. Exact preservation of Hecke eigenform relations (for every prime `p`, `k ≥ 1`, `ε : ℂ`,
   representing `χ(p)²` in the classical lift): if `a` satisfies Shimura's half-integral
   weight `T(p²)` eigenvalue relation
   `λ · a(t m²) = a(t (p m)²) + (if p ∣ m then ε p^{2k-1} a(t (m/p)²) else ψ(p) p^{k-1} a(t m²))`
   for every `m ≥ 1`, then `b_t` satisfies the exact weight-`2k` Hecke eigenvalue relation
   `b_t(p n) + (if p ∣ n then ε p^{2k-1} b_t(n / p) else 0) = λ · b_t(n)` for every `n ≥ 1`
   (and hence so does the normalized sequence `b_t(n) / a(t)` whenever `a(t) ≠ 0`).
3. Nebentypus squaring check (catching the question's final-line typo `χ` vs `χ²`):
   for every Dirichlet character `χ : DirichletCharacter ℂ M`, `χ ^ 2 = χ ↔ χ = 1`,
   and for any nontrivial real character (`χ ^ 2 = 1`, `χ ≠ 1`), `χ ^ 2 ≠ χ`.

Not formalized: Ueda's definition of half-integral weight newforms, modularity / level
lowering (`2N` vs `4N`) for `Sh_t(f)`, and Mao's generalized Shimura correspondence.
Credit: @yhay81
-/

namespace OMA.S_mo_310817

/-- The `n`-th Fourier coefficient of the `t`-th Shimura lift
`b_t(n) = ∑_{d ∣ n} ψ(d) · d^{k-1} · a(t · (n / d)²)`. -/
def shimuraCoeff (k t : ℕ) (ψ a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, ψ d * (d : ℂ) ^ (k - 1) * a (t * (n / d) ^ 2)

/-- The Dirichlet-series convolution factor `d ↦ ψ(d) · d^{k-1}`. -/
def shimuraFactor (k : ℕ) (ψ : ℕ → ℂ) : ArithmeticFunction ℂ :=
  ⟨fun d ↦ if d = 0 then 0 else ψ d * (d : ℂ) ^ (k - 1), by simp⟩

/-- The square-indexed sequence `m ↦ a(t · m²)`. -/
def sqSubseq (t : ℕ) (a : ℕ → ℂ) : ArithmeticFunction ℂ :=
  ⟨fun m ↦ if m = 0 then 0 else a (t * m ^ 2), by simp⟩

theorem main :
    (∀ (k t : ℕ) (ψ a : ℕ → ℂ),
      (∀ n : ℕ, 1 ≤ n →
        (shimuraFactor k ψ * sqSubseq t a) n = shimuraCoeff k t ψ a n) ∧
      (ψ 1 = 1 → shimuraCoeff k t ψ a 1 = a t)) ∧
    (∀ (k t : ℕ) (ψ a : ℕ → ℂ) (s : ℂ),
      LSeriesSummable (fun d ↦ shimuraFactor k ψ d) s →
      LSeriesSummable (fun m ↦ sqSubseq t a m) s →
      LSeries (fun n ↦ shimuraCoeff k t ψ a n) s =
        LSeries (fun d ↦ ψ d) (s - (k - 1 : ℕ)) * LSeries (fun m ↦ sqSubseq t a m) s) ∧
    (∀ (k t p : ℕ) (ψ a : ℕ → ℂ) (lam eps : ℂ),
      p.Prime → 1 ≤ k →
      (∀ x y : ℕ, ψ (x * y) = ψ x * ψ y) →
      (∀ m : ℕ, 1 ≤ m →
        lam * a (t * m ^ 2) =
          a (t * (p * m) ^ 2) +
            (if p ∣ m then eps * (p : ℂ) ^ (2 * k - 1) * a (t * (m / p) ^ 2)
             else ψ p * (p : ℂ) ^ (k - 1) * a (t * m ^ 2))) →
      ∀ n : ℕ, 1 ≤ n →
        shimuraCoeff k t ψ a (p * n) +
          (if p ∣ n then eps * (p : ℂ) ^ (2 * k - 1) * shimuraCoeff k t ψ a (n / p) else 0) =
          lam * shimuraCoeff k t ψ a n) ∧
    (∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M),
      (χ ^ 2 = χ ↔ χ = 1) ∧
      (χ ^ 2 = 1 → χ ≠ 1 → χ ^ 2 ≠ χ)) := by
  sorry

end OMA.S_mo_310817
