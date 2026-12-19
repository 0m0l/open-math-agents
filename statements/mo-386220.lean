import Mathlib.Logic.Basic

/-!
# Problem mo-386220: Making precise how the modular cocycle `c/(cτ + d)` is the generator of `H¹(ℳ_ell, ω⊗²) ≅ ℤ/12`

Over `ℤ`, the moduli stack of elliptic curves `ℳ_ell` is presented by the integral
Weierstrass Hopf algebroid `(A, Γ)` with universal curve
`y² + a₁ x y + a₃ y = x³ + a₂ x² + a₄ x + a₆` and coordinate-change groupoid
`(u, r, s, t)` acting by `x = u² x' + r`, `y = u³ y' + u² s x' + t`.

This formalizes the exact integral mechanism linking the analytic modular 1-cocycle
`κ(γ, τ) = c / (cτ + d)` and quasimodular transformation `E₂|_γ - E₂ = 12 c / (cτ + d)`
to the order-12 generator of `H¹(ℳ_ell, ω⊗²) ≅ ℤ/12` (and similarly the order-2
generator of `H¹(ℳ_ell, ω) ≅ ℤ/2`):

1. **Analytic `SL₂(ℤ)` cocycle law**: For `γ₁, γ₂ ∈ SL₂(ℤ)`, the automorphy factor
   `j(γ, τ) = cτ + d` and the weight-2 modular 1-cocycle `κ(γ, τ) = c / (cτ + d)`
   satisfy the exact cleared-denominator 1-cocycle identities
   `c₁₂ τ + d₁₂ = c₁(a₂ τ + b₂) + d₁(c₂ τ + d₂)` and
   `c₁₂ (c₂ τ + d₂) = c₁ + c₂ (c₁₂ τ + d₁₂)`.
2. **Integral Weierstrass Hopf algebroid `(A, Γ)`**: Explicit groupoid composition
   `(u₁, r₁, s₁, t₁) ∘ (u₂, r₂, s₂, t₂)` matches nested Weierstrass coordinate
   substitutions and is associative; `r` satisfies the weight-2 1-cocycle law
   `r₁₂ = r₁ + u₁² r₂`, and `s` satisfies the weight-1 1-cocycle law `s₁₂ = s₁ + u₁ s₂`.
3. **Exact order 12 in `H¹(ℳ_ell, ω⊗²) ≅ ℤ/12` over `ℤ`**:
   Under `(u, r, s, t)`, the Weierstrass invariant `b₂ = a₁² + 4 a₂` transforms by
   `u² b₂' - b₂ = 12 r` (with all `s`-terms cancelling identically over `ℤ`), matching
   `E₂|_γ - E₂ = 12 · κ(γ, τ)`. Moreover, among all weight-2 Weierstrass polynomials
   `α a₁² + β a₂ ∈ ℤ[a₁, a₂]`, the coboundary `u² f' - f` equals `n · r` identically
   if and only if `12 ∣ n` (forcing `β = 4α`, `f = α b₂`).
4. **Exact order 2 in `H¹(ℳ_ell, ω) ≅ ℤ/2` over `ℤ`**:
   The weight-1 invariant `a₁` transforms by `u a₁' - a₁ = 2 s`, and among all
   weight-1 Weierstrass polynomials `α a₁ ∈ ℤ[a₁]`, the coboundary `u f' - f` equals
   `n · s` identically if and only if `2 ∣ n`.
-/

namespace OMA.S_mo_386220

/-- Matrix product of `2 × 2` integer matrices `(a, b, c, d)`. -/
def mat2Mul (m₁ m₂ : Int × Int × Int × Int) : Int × Int × Int × Int :=
  (m₁.1 * m₂.1 + m₁.2.1 * m₂.2.2.1,
   m₁.1 * m₂.2.1 + m₁.2.1 * m₂.2.2.2,
   m₁.2.2.1 * m₂.1 + m₁.2.2.2 * m₂.2.2.1,
   m₁.2.2.1 * m₂.2.1 + m₁.2.2.2 * m₂.2.2.2)

/-- Determinant `a d - b c` of a `2 × 2` integer matrix. -/
def mat2Det (m : Int × Int × Int × Int) : Int :=
  m.1 * m.2.2.2 - m.2.1 * m.2.2.1

/-- Weierstrass coordinate substitution `(x, y) = (u² x' + r, u³ y' + u² s x' + t)`. -/
def weierSubst (g : Int × Int × Int × Int) (xy : Int × Int) : Int × Int :=
  (g.1 * g.1 * xy.1 + g.2.1,
   g.1 * g.1 * g.1 * xy.2 + g.1 * g.1 * g.2.2.1 * xy.1 + g.2.2.2)

/-- Composition in the Weierstrass coordinate-change groupoid `Γ = A[u±¹, r, s, t]`. -/
def weierComp (g₁ g₂ : Int × Int × Int × Int) : Int × Int × Int × Int :=
  (g₁.1 * g₂.1,
   g₁.2.1 + g₁.1 * g₁.1 * g₂.2.1,
   g₁.2.2.1 + g₁.1 * g₂.2.2.1,
   g₁.2.2.2 + g₁.1 * g₁.1 * g₁.2.2.1 * g₂.2.1 + g₁.1 * g₁.1 * g₁.1 * g₂.2.2.2)

/-- Weight-1 Weierstrass transformation `u a₁' = a₁ + 2 s`. -/
def a1Trans (a₁ s : Int) : Int :=
  a₁ + 2 * s

/-- Weight-2 Weierstrass transformation `u² a₂' = a₂ - s a₁ + 3 r - s²`. -/
def a2Trans (a₁ a₂ r s : Int) : Int :=
  a₂ - s * a₁ + 3 * r - s * s

/-- Classical Weierstrass invariant `b₂ = a₁² + 4 a₂` of weight 2. -/
def b2Inv (a₁ a₂ : Int) : Int :=
  a₁ * a₁ + 4 * a₂

/-- Exact Hopf-algebroid coboundary `u² f' - f` of a weight-2 polynomial `α a₁² + β a₂`. -/
def wt2Cobound (α β a₁ a₂ r s : Int) : Int :=
  α * (a1Trans a₁ s) * (a1Trans a₁ s) + β * a2Trans a₁ a₂ r s - (α * a₁ * a₁ + β * a₂)

/-- Exact Hopf-algebroid coboundary `u f' - f` of a weight-1 polynomial `α a₁`. -/
def wt1Cobound (α a₁ s : Int) : Int :=
  α * a1Trans a₁ s - α * a₁

theorem main :
    -- (1) Exact `SL₂(ℤ)` automorphy and weight-2 modular 1-cocycle laws for `c / (cτ + d)`:
    (∀ m₁ m₂ : Int × Int × Int × Int, ∀ τ : Int,
      mat2Det m₂ = 1 →
      let m₁₂ := mat2Mul m₁ m₂
      (m₁₂.2.2.1 * τ + m₁₂.2.2.2 =
        m₁.2.2.1 * (m₂.1 * τ + m₂.2.1) + m₁.2.2.2 * (m₂.2.2.1 * τ + m₂.2.2.2)) ∧
      (m₁₂.2.2.1 * (m₂.2.2.1 * τ + m₂.2.2.2) =
        m₁.2.2.1 + m₂.2.2.1 * (m₁₂.2.2.1 * τ + m₁₂.2.2.2))) ∧
    -- (2) Integral Weierstrass Hopf algebroid groupoid composition:
    --     faithfulness on `(x, y)`, associativity, and exact 1-cocycle laws for `r` and `s`:
    ((∀ g₁ g₂ : Int × Int × Int × Int, ∀ xy : Int × Int,
        weierSubst g₁ (weierSubst g₂ xy) = weierSubst (weierComp g₁ g₂) xy) ∧
      (∀ g₁ g₂ g₃ : Int × Int × Int × Int,
        weierComp (weierComp g₁ g₂) g₃ = weierComp g₁ (weierComp g₂ g₃))) ∧
    -- (3) Exact order-12 theorem for `[r] ∈ H¹(ℳ_ell, ω⊗²) ≅ ℤ/12` over `ℤ`:
    ((∀ a₁ a₂ r s : Int,
        b2Inv (a1Trans a₁ s) (a2Trans a₁ a₂ r s) - b2Inv a₁ a₂ = 12 * r) ∧
      (∀ n : Int,
        (∃ α β : Int, ∀ a₁ a₂ r s : Int, wt2Cobound α β a₁ a₂ r s = n * r) ↔
          (12 : Int) ∣ n)) ∧
    -- (4) Exact order-2 theorem for `[s] ∈ H¹(ℳ_ell, ω) ≅ ℤ/2` over `ℤ`:
    ((∀ a₁ s : Int, a1Trans a₁ s - a₁ = 2 * s) ∧
      (∀ n : Int,
        (∃ α : Int, ∀ a₁ s : Int, wt1Cobound α a₁ s = n * s) ↔
          (2 : Int) ∣ n)) := by
  sorry

end OMA.S_mo_386220
