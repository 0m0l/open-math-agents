import Mathlib

/-!
# Indicial Family, Weight Shift, and High-Frequency Ellipticity of `b`-Operators

Source: https://mathoverflow.net/q/512366 (question body).

The question asks why the indicial spectrum `spec_b(P)` can be defined for an elliptic
`b`-differential operator `P : x^α H_b^{k+m}(X; E) → x^α H_b^m(X; F)` mapping between
different Sobolev spaces, and whether Melrose's Theorem 5.60 (Fredholm iff
`α ∉ -Im spec_b(P)`, index independent of `m`) holds as stated for vector bundles.

This statement formalizes the algebraic and Fourier-analytic mechanism behind the
indicial family on a trivialized collar `E = F = ℂ^N`:
1. Mellin conjugation of a matrix-valued constant-coefficient model `b`-operator
   `P = ∑_{j=0}^k A_j (x ∂_x)^j` (`A_j ∈ M_N(ℂ)`): for every `x > 0`, `z ∈ ℂ`, and
   `v ∈ ℂ^N`, `x^{-z} P(x^z v) = I_P(z) v`, where `I_P(z) = ∑_{j=0}^k A_j z^j` is a
   matrix polynomial acting between the finite-dimensional fibers `ℂ^N → ℂ^N`
   (independent of the Sobolev regularity `m`).
2. Weight shift (explaining the sign `-Im spec_b(P)`): conjugating `P` by the weight
   `x^α` yields `P_α = x^{-α} P x^α = ∑_{j=0}^k A_j (x ∂_x + α)^j`, whose indicial
   family evaluated along the Mellin frequency line `z = i λ` (`λ ∈ ℝ`) satisfies
   `I_{P_α}(i λ) = I_P(i (λ - i α))`. Thus `det I_{P_α}(i λ) ≠ 0` for all `λ ∈ ℝ`
   if and only if `α ∉ {-μ.im | det I_P(i μ) = 0}`.
3. Ellipticity implies high-frequency invertibility and finite indicial spectrum on
   every horizontal line: if the top symbol `A_k ∈ M_N(ℂ)` is invertible (`det A_k ≠ 0`),
   then for every `α ∈ ℝ` there exist `R > 0` and `C > 0` such that for all `|λ| ≥ R`,
   `I_P(i λ + α)` is invertible and satisfies the elliptic estimate
   `C ‖v‖ (1 + |λ|)^k ≤ ‖I_P(i λ + α) v‖` uniformly for `v ∈ ℂ^N`, and the set
   `{λ ∈ ℝ | det I_P(i λ + α) = 0}` is finite (at most `k * N` points).
4. Consequently, when `det A_k ≠ 0` and `α ∉ -Im spec_b(P)`, `I_P(i λ + α)` yields a
   two-sided uniform elliptic equivalence `c (1 + |λ|)^k ‖v‖ ≤ ‖I_P(i λ + α) v‖ ≤
   C (1 + |λ|)^k ‖v‖` for all `λ ∈ ℝ`, `v ∈ ℂ^N` (the exact symbol bound making
   `P : x^α H_b^{k+m} → x^α H_b^m` an isomorphism on the model cylinder for every `m ∈ ℝ`).

Note on the bundle nuance in Melrose Theorem 5.60: the theorem requires `rank E = rank F`
(implicit in square matrix `A_k` invertibility here, which is necessary for `I_P(z)` to
be invertible at all); the full manifold-with-boundary Fredholm parametrix construction
and APS index theorem are not formalized here.

Conventions: `Matrix (Fin N) (Fin N) ℂ` represents `End(ℂ^N)` with operator norm
induced by the Euclidean `ℓ²` or `sup` norm `‖v‖` on `Fin N → ℂ`. `cpow` is used for
`x^z` on `x > 0`.
`Credit: @yhay81`.
-/

namespace OMA.S_mo_512366

open Complex Matrix

/-- Recursive application of the `b`-derivative `x ∂_x` to a function `ℝ → ℂ`. -/
noncomputable def bDerivIter : ℕ → (ℝ → ℂ) → (ℝ → ℂ)
  | 0, f => f
  | j + 1, f => fun x => (x : ℂ) * deriv (bDerivIter j f) x

/-- Matrix-valued model `b`-differential operator `∑_{j=0}^k A_j (x ∂_x)^j`. -/
noncomputable def bOp {N : ℕ} (k : ℕ) (A : Fin (k + 1) → Matrix (Fin N) (Fin N) ℂ)
    (u : ℝ → (Fin N → ℂ)) (x : ℝ) : Fin N → ℂ :=
  ∑ j : Fin (k + 1), (A j).mulVec (fun r => bDerivIter j.val (fun t => u t r) x)

/-- Indicial polynomial `I_P(z) = ∑_{j=0}^k z^j A_j`. -/
def indicial {N : ℕ} (k : ℕ) (A : Fin (k + 1) → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ∑ j : Fin (k + 1), (z ^ j.val) • A j

/-- Indicial spectrum `{μ ∈ ℂ | det I_P(i μ) = 0}` following Melrose's `x^{iμ}` convention. -/
def specB {N : ℕ} (k : ℕ) (A : Fin (k + 1) → Matrix (Fin N) (Fin N) ℂ) : Set ℂ :=
  {μ : ℂ | (indicial k A (Complex.I * μ)).det = 0}

/-- Exact Mellin conjugation, weight-shift relation, high-frequency invertibility,
and global uniform elliptic symbol bounds for matrix `b`-differential operators. -/
theorem main :
    -- (1) Indicial action on Mellin powers `x^z v` for `x > 0`, `z ∈ ℂ`, `v ∈ ℂ^N`.
    (∀ (N k : ℕ) (A : Fin (k + 1) → Matrix (Fin N) (Fin N) ℂ)
       (z : ℂ) (v : Fin N → ℂ) (x : ℝ),
      0 < x →
      let px : ℝ → ℂ := fun t => (t : ℂ) ^ z
      (fun r => (x : ℂ) ^ (-z) * bOp k A (fun t s => px t * v s) x r) =
        (indicial k A z).mulVec v) ∧
    -- (2) Weight shift: `x^{-α} P (x^α u)` has indicial family `λ ↦ I_P(i λ + α)`,
    --     and `det I_P(i λ + α) ≠ 0` for all `λ ∈ ℝ` iff `α ∉ -Im(spec_b(P))`.
    (∀ (N k : ℕ) (A : Fin (k + 1) → Matrix (Fin N) (Fin N) ℂ) (α : ℝ),
      (∀ lam : ℝ,
        indicial k A (Complex.I * (lam : ℂ) + (α : ℂ)) =
        indicial k A (Complex.I * ((lam : ℂ) - Complex.I * (α : ℂ)))) ∧
      ((∀ lam : ℝ, (indicial k A (Complex.I * (lam : ℂ) + (α : ℂ))).det ≠ 0) ↔
        ∀ μ ∈ specB k A, α ≠ -μ.im)) ∧
    -- (3) High-frequency ellipticity and finiteness of the line spectrum when `det A_k ≠ 0`.
    (∀ (N k : ℕ) (A : Fin (k + 1) → Matrix (Fin N) (Fin N) ℂ) (α : ℝ),
      (A (Fin.last k)).det ≠ 0 →
      (∃ R c : ℝ, 0 < R ∧ 0 < c ∧
        ∀ lam : ℝ, R ≤ |lam| →
          (indicial k A (Complex.I * (lam : ℂ) + (α : ℂ))).det ≠ 0 ∧
          ∀ v : Fin N → ℂ,
            c * (1 + |lam|) ^ k * ‖v‖ ≤
              ‖(indicial k A (Complex.I * (lam : ℂ) + (α : ℂ))).mulVec v‖) ∧
      Set.Finite {lam : ℝ | (indicial k A (Complex.I * (lam : ℂ) + (α : ℂ))).det = 0}) ∧
    -- (4) Uniform two-sided symbol equivalence whenever `det A_k ≠ 0` and
    --     `α ∉ -Im(spec_b(P))`.
    (∀ (N k : ℕ) (A : Fin (k + 1) → Matrix (Fin N) (Fin N) ℂ) (α : ℝ),
      (A (Fin.last k)).det ≠ 0 →
      (∀ μ ∈ specB k A, α ≠ -μ.im) →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ (lam : ℝ) (v : Fin N → ℂ),
          c * (1 + |lam|) ^ k * ‖v‖ ≤
            ‖(indicial k A (Complex.I * (lam : ℂ) + (α : ℂ))).mulVec v‖ ∧
          ‖(indicial k A (Complex.I * (lam : ℂ) + (α : ℂ))).mulVec v‖ ≤
            C * (1 + |lam|) ^ k * ‖v‖) := by
  sorry

end OMA.S_mo_512366
