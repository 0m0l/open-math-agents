import Mathlib

/-!
# Positive `(n-1, n-1)`-forms are `(n-1)`-st powers of Hermitian forms

Source: https://arxiv.org/abs/2407.04623 (Section 4, Claim `\ref{_Gauduchon_form_is_power_Claim_}`
and the immediately following Remark on the Gauduchon cone).

Claim `\ref{_Gauduchon_form_is_power_Claim_}` states that on an `n`-dimensional
complex manifold (pointwise, on `T_p M ≅ ℂ^n`) with a fixed positive volume form
`Vol`, a real `(n-1, n-1)`-form `η` defines a Hermitian form on `Λ^{1,0} T^*M` by
`⟨x, y⟩_η := (η ∧ i x ∧ ȳ) / Vol`; this Hermitian form is positive definite if and
only if `η = α^{n-1}` for a positive definite Hermitian `(1,1)`-form `α` on `TM`.
The following Remark deduces that the set of strictly positive `(n-1, n-1)`-forms
(and hence Gauduchon forms) is a convex cone.

Conventions mapped to Mathlib:
- Pointwise at a point `p ∈ M`, fix a complex basis identifying `T_p M ≃ ℂ^n`
  with standard positive volume form `Vol = ∏_{j=1}^n (i dz_j ∧ d\bar{z}_j)`.
- A real `(1,1)`-form `α = ∑_{j,k} A_{jk} (i dz_j ∧ d\bar{z}_k)` corresponds to a
  Hermitian matrix `A : Matrix (Fin n) (Fin n) ℂ` (positive definite iff `A.PosDef`).
- Expanding `(α + t (i x ∧ ȳ))^n = α^n + n t (α^{n-1} ∧ i x ∧ ȳ)` and using
  `ω^n = n! det(M_ω) Vol` identifies the pairing `(α^{n-1} ∧ i x ∧ ȳ) / Vol` with
  `formPairing A x y = (n - 1)! * (star y ⬝ᵥ A.adjugate.mulVec x)`, represented by
  the Hermitian matrix `powerMatrix A = ((n - 1)! : ℂ) • A.adjugate`.
- For `n ≥ 2` and every `H : Matrix (Fin n) (Fin n) ℂ`, we prove:
  1. `H.PosDef ↔ ∃ A, A.PosDef ∧ powerMatrix A = H` (and uniqueness:
     `H.PosDef → ∃! A, A.PosDef ∧ powerMatrix A = H`);
  2. the exact rank-1 determinant identity
     `(A + t • Matrix.vecMulVec x (star y)).det = A.det + t * (star y ⬝ᵥ A.adjugate.mulVec x)`
     for invertible `A` (justifying the wedge-power formula);
  3. `GL_n(ℂ)` covariance: under `A ↦ gᴴ A g` (with `Vol` scaling by `|det g|²`),
     `powerMatrix (gᴴ * A * g) = (g.det * star g.det) • (g⁻¹ * powerMatrix A * gᴴ⁻¹)`;
  4. the Remark: the image `{powerMatrix A | A.PosDef}` is a pointed convex cone
     (closed under addition and positive real scaling, containing no `H` and `-H`).

Not stated: global `dd^c`-closedness of Gauduchon forms on a complex manifold
(the statement captures the pointwise linear-algebraic content of Claim
`\ref{_Gauduchon_form_is_power_Claim_}` and the cone property from its Remark;
smoothness of `A` as a function of `H` follows from the explicit formula
`A = ((n - 1)! * (det H / ((n - 1)!)^n)^{1/(n-1)}) • H⁻¹`, and for `n = 1`,
`α^0 = 1` gives only the scalar `1` rather than arbitrary positive `H`).

Credit: @yhay81
-/

namespace OMA.S_arxiv_2407_04623

open scoped Matrix ComplexOrder

/-- Matrix representing the `(n-1)`-st wedge power `α^{n-1}` paired with `i x ∧ ȳ / Vol`. -/
noncomputable def powerMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ((Nat.factorial (n - 1) : ℂ)) • A.adjugate

/-- Pointwise Hermitian pairing `⟨x, y⟩_{α^{n-1}} = (α^{n-1} ∧ i x ∧ ȳ) / Vol`. -/
noncomputable def formPairing {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) : ℂ :=
  star y ⬝ᵥ (powerMatrix A).mulVec x

/-- The set of matrices representing `(n-1)`-st powers of positive definite Hermitian forms. -/
def isPowerPos {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ A : Matrix (Fin n) (Fin n) ℂ, A.PosDef ∧ powerMatrix A = H

theorem main :
    ∀ (n : ℕ) (_hn : 2 ≤ n),
      (∀ H : Matrix (Fin n) (Fin n) ℂ, H.PosDef ↔ isPowerPos H) ∧
      (∀ H : Matrix (Fin n) (Fin n) ℂ, H.PosDef →
        ∃! A : Matrix (Fin n) (Fin n) ℂ, A.PosDef ∧ powerMatrix A = H) ∧
      (∀ (A : Matrix (Fin n) (Fin n) ℂ) (_hA : IsUnit A.det) (x y : Fin n → ℂ) (t : ℂ),
        (A + t • Matrix.vecMulVec x (star y)).det =
          A.det + t * (star y ⬝ᵥ A.adjugate.mulVec x)) ∧
      (∀ (A g : Matrix (Fin n) (Fin n) ℂ) (_hg : IsUnit g.det),
        powerMatrix (gᴴ * A * g) =
          (g.det * star g.det) • (g⁻¹ * powerMatrix A * (gᴴ)⁻¹)) ∧
      (∀ H₁ H₂ : Matrix (Fin n) (Fin n) ℂ,
        isPowerPos H₁ → isPowerPos H₂ → isPowerPos (H₁ + H₂)) ∧
      (∀ (t : ℝ) (H : Matrix (Fin n) (Fin n) ℂ),
        0 < t → isPowerPos H → isPowerPos ((t : ℂ) • H)) ∧
      (∀ H : Matrix (Fin n) (Fin n) ℂ, ¬ (isPowerPos H ∧ isPowerPos (-H))) := by sorry

end OMA.S_arxiv_2407_04623
